#!/usr/bin/env python3
"""
TSLA & FLNC Pre-Market Cloud Monitor (GitHub Actions + Email).

Fetches daily OHLCV, pre-market price, SMAs (20/50/200), RSI(14),
official SEC EDGAR filings, and recent news RSS feeds, then evaluates
user-defined add-position / take-profit / risk-control rules and sends
a mobile-friendly HTML email report.
"""

from __future__ import annotations

import argparse
import datetime as dt
import email.utils
import gzip
import html
import http.client
import json
import os
import smtplib
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

try:
    import yfinance as yf  # type: ignore
except ImportError:
    yf = None


USER_AGENT = "StockMonitor/1.0 (Personal Portfolio Monitor; contact@example.com)"
BROWSER_UA = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
)

SEVERITY_RANK = {"RED": 4, "GREEN": 3, "YELLOW": 2, "WHITE": 1}
SEVERITY_META = {
    "RED": {"emoji": "🔴", "bg": "#FEF2F2", "border": "#DC2626", "text": "#991B1B", "tag": "风控预警"},
    "GREEN": {"emoji": "🟢", "bg": "#ECFDF5", "border": "#059669", "text": "#065F46", "tag": "触发操作信号"},
    "YELLOW": {"emoji": "🟡", "bg": "#FFFBEB", "border": "#D97706", "text": "#92400E", "tag": "重点关注"},
    "WHITE": {"emoji": "⚪", "bg": "#F8FAFC", "border": "#64748B", "text": "#334155", "tag": "正常观察"},
}


try:
    import certifi  # type: ignore
except ImportError:
    certifi = None


def build_ssl_context() -> ssl.SSLContext:
    if certifi is not None:
        return ssl.create_default_context(cafile=certifi.where())
    for ca_path in ("/etc/ssl/cert.pem", "/etc/ssl/certs/ca-certificates.crt"):
        if os.path.exists(ca_path):
            return ssl.create_default_context(cafile=ca_path)
    return ssl.create_default_context()


def http_get_bytes(url: str, headers: Optional[Dict[str, str]] = None, timeout: int = 25, retries: int = 3) -> bytes:
    merged = {"User-Agent": BROWSER_UA, "Accept-Encoding": "gzip"}
    if headers:
        merged.update(headers)
    last_exc: Optional[Exception] = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers=merged)
            with urllib.request.urlopen(req, timeout=timeout, context=build_ssl_context()) as resp:
                data = resp.read()
                if resp.headers.get("Content-Encoding", "").lower() == "gzip":
                    data = gzip.decompress(data)
                return data
        except (http.client.IncompleteRead, urllib.error.URLError, TimeoutError, OSError) as exc:
            last_exc = exc
            if attempt < retries - 1:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    assert last_exc is not None
    raise last_exc


def compute_sma(values: List[float], window: int) -> Optional[float]:
    if len(values) < window:
        return None
    return sum(values[-window:]) / window


def compute_rsi(values: List[float], period: int = 14) -> Optional[float]:
    """Wilder's smoothed RSI(14)."""
    if len(values) < period + 1:
        return None
    deltas = [values[i] - values[i - 1] for i in range(1, len(values))]
    gains = [max(d, 0.0) for d in deltas]
    losses = [abs(min(d, 0.0)) for d in deltas]

    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period

    for i in range(period, len(deltas)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period

    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return 100.0 - (100.0 / (1.0 + rs))


def fetch_market_data_yahoo_v8(symbol: str) -> Dict[str, Any]:
    """Fetch 1-year daily bars + live pre/post metadata directly from Yahoo Finance v8 chart API."""
    url = (
        f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(symbol)}"
        "?interval=1d&range=1y&includePrePost=true"
    )
    raw = json.loads(http_get_bytes(url, headers={"User-Agent": BROWSER_UA}).decode("utf-8"))
    result = raw["chart"]["result"][0]
    meta = result.get("meta", {})
    timestamps = result.get("timestamp", [])
    quote = result["indicators"]["quote"][0]
    closes_raw = quote.get("close", [])
    volumes_raw = quote.get("volume", [])
    highs_raw = quote.get("high", [])
    lows_raw = quote.get("low", [])

    bars: List[Tuple[str, float, float, float, int]] = []
    for ts, c, h, l, v in zip(timestamps, closes_raw, highs_raw, lows_raw, volumes_raw):
        if c is None:
            continue
        bar_date = dt.datetime.fromtimestamp(ts, tz=dt.timezone.utc).strftime("%Y-%m-%d")
        bars.append((bar_date, float(c), float(h or c), float(l or c), int(v or 0)))

    if len(bars) < 2:
        raise RuntimeError(f"Insufficient historical bars returned for {symbol}")

    closes = [b[1] for b in bars]
    volumes = [b[4] for b in bars]

    latest_date, latest_close, latest_high, latest_low, latest_vol = bars[-1]
    prev_close = bars[-2][1]

    # Prefer Yahoo meta regularMarketPrice if fresher
    reg_price = meta.get("regularMarketPrice")
    if isinstance(reg_price, (int, float)) and reg_price > 0:
        latest_close = float(reg_price)

    reg_vol = meta.get("regularMarketVolume")
    if isinstance(reg_vol, (int, float)) and reg_vol > 0:
        latest_vol = int(reg_vol)

    # Check intraday/pre-market quote via 1d 5m chart
    pre_price: Optional[float] = None
    pre_change_pct: Optional[float] = None
    try:
        intraday_url = (
            f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(symbol)}"
            "?interval=5m&range=1d&includePrePost=true"
        )
        iraw = json.loads(http_get_bytes(intraday_url, headers={"User-Agent": BROWSER_UA}).decode("utf-8"))
        ires = iraw["chart"]["result"][0]
        imeta = ires.get("meta", {})
        trading_period = imeta.get("currentTradingPeriod", {})
        pre_period = trading_period.get("pre", {})
        now_ts = int(dt.datetime.now(dt.timezone.utc).timestamp())
        icloses = ires["indicators"]["quote"][0].get("close", [])
        itimes = ires.get("timestamp", [])
        if pre_period and pre_period.get("start", 0) <= now_ts <= pre_period.get("end", 0):
            valid_pre = [c for t, c in zip(itimes, icloses) if c is not None and t >= pre_period["start"]]
            if valid_pre:
                pre_price = float(valid_pre[-1])
                if latest_close > 0:
                    pre_change_pct = (pre_price - latest_close) / latest_close * 100.0
    except Exception:
        pass

    prev_vols = [v for v in volumes[-21:-1] if v > 0]
    avg_vol_20 = (sum(prev_vols) / len(prev_vols)) if prev_vols else None
    vol_ratio = (latest_vol / avg_vol_20) if (avg_vol_20 and avg_vol_20 > 0) else None
    daily_change_pct = ((latest_close - prev_close) / prev_close * 100.0) if prev_close else 0.0

    return {
        "symbol": symbol,
        "source": "Yahoo Finance v8",
        "latest_date": latest_date,
        "price": latest_close,
        "prev_close": prev_close,
        "daily_change_pct": daily_change_pct,
        "day_high": latest_high,
        "day_low": latest_low,
        "volume": latest_vol,
        "avg_vol_20": avg_vol_20,
        "vol_ratio": vol_ratio,
        "pre_price": pre_price,
        "pre_change_pct": pre_change_pct,
        "sma20": compute_sma(closes, 20),
        "sma50": compute_sma(closes, 50),
        "sma200": compute_sma(closes, 200),
        "rsi14": compute_rsi(closes, 14),
        "high_52w": max(b[2] for b in bars),
        "low_52w": min(b[3] for b in bars),
    }


def fetch_market_data_yfinance(symbol: str) -> Dict[str, Any]:
    """Fetch market data via yfinance if available."""
    if yf is None:
        raise RuntimeError("yfinance not installed")
    ticker = yf.Ticker(symbol)
    hist = ticker.history(period="1y", interval="1d", auto_adjust=False)
    if hist is None or len(hist) < 2:
        raise RuntimeError(f"yfinance returned insufficient data for {symbol}")

    closes = [float(x) for x in hist["Close"].dropna().tolist()]
    volumes = [int(x) for x in hist["Volume"].fillna(0).tolist()]
    highs = [float(x) for x in hist["High"].dropna().tolist()]
    lows = [float(x) for x in hist["Low"].dropna().tolist()]
    latest_date = hist.index[-1].strftime("%Y-%m-%d")

    latest_close = closes[-1]
    prev_close = closes[-2]
    latest_vol = volumes[-1]

    pre_price: Optional[float] = None
    pre_change_pct: Optional[float] = None
    session_label = "收盘"
    try:
        info = ticker.info or {}
        market_state = str(info.get("marketState") or "").upper()
        if market_state == "REGULAR":
            session_label = "盘中实时"
            reg_p = info.get("regularMarketPrice")
            if isinstance(reg_p, (int, float)) and reg_p > 0:
                latest_close = float(reg_p)
            reg_v = info.get("regularMarketVolume")
            if isinstance(reg_v, (int, float)) and reg_v > 0:
                latest_vol = int(reg_v)
            reg_prev = info.get("regularMarketPreviousClose") or info.get("previousClose")
            if isinstance(reg_prev, (int, float)) and reg_prev > 0:
                prev_close = float(reg_prev)
        elif market_state in ("PRE", "PREPRE") and info.get("preMarketPrice"):
            session_label = "盘前"
            pre_price = float(info["preMarketPrice"])
            if latest_close > 0:
                pre_change_pct = (pre_price - latest_close) / latest_close * 100.0
    except Exception:
        pass

    prev_vols = [v for v in volumes[-21:-1] if v > 0]
    avg_vol_20 = (sum(prev_vols) / len(prev_vols)) if prev_vols else None
    vol_ratio = (latest_vol / avg_vol_20) if (avg_vol_20 and avg_vol_20 > 0) else None
    daily_change_pct = ((latest_close - prev_close) / prev_close * 100.0) if prev_close else 0.0

    return {
        "symbol": symbol,
        "source": "yfinance",
        "session_label": session_label,
        "latest_date": latest_date,
        "price": latest_close,
        "prev_close": prev_close,
        "daily_change_pct": daily_change_pct,
        "day_high": highs[-1],
        "day_low": lows[-1],
        "volume": latest_vol,
        "avg_vol_20": avg_vol_20,
        "vol_ratio": vol_ratio,
        "pre_price": pre_price,
        "pre_change_pct": pre_change_pct,
        "sma20": compute_sma(closes, 20),
        "sma50": compute_sma(closes, 50),
        "sma200": compute_sma(closes, 200),
        "rsi14": compute_rsi(closes, 14),
        "high_52w": max(highs),
        "low_52w": min(lows),
    }


def fetch_nasdaq_premarket(symbol: str, regular_close: float) -> Tuple[Optional[float], Optional[float]]:
    """Best-effort fetch of live pre-market quote from Nasdaq's public quote API."""
    url = f"https://api.nasdaq.com/api/quote/{urllib.parse.quote(symbol)}/info?assetclass=stocks"
    headers = {
        "User-Agent": BROWSER_UA,
        "Accept": "application/json, text/plain, */*",
        "Origin": "https://www.nasdaq.com",
        "Referer": "https://www.nasdaq.com/",
    }
    try:
        raw = json.loads(http_get_bytes(url, headers=headers, timeout=15).decode("utf-8"))
        data = raw.get("data") or {}
        sec = data.get("secondaryData") or {}
        if data.get("marketStatus", "").lower() in ("pre-market", "premarket") or sec.get("lastSalePrice"):
            price_str = (sec.get("lastSalePrice") or "").replace("$", "").replace(",", "").strip()
            if price_str and price_str != "N/A":
                pre_p = float(price_str)
                if pre_p > 0 and regular_close > 0:
                    return pre_p, (pre_p - regular_close) / regular_close * 100.0
    except Exception:
        pass
    return None, None


def fetch_market_data_stooq(symbol: str) -> Dict[str, Any]:
    """Reliable free fallback using Stooq official daily CSV + Nasdaq pre-market API."""
    stooq_sym = f"{symbol.lower()}.us"
    url = f"https://stooq.com/q/d/l/?s={urllib.parse.quote(stooq_sym)}&i=d"
    text = http_get_bytes(url, headers={"User-Agent": BROWSER_UA}, timeout=20).decode("utf-8")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if len(lines) < 3 or not lines[0].lower().startswith("date,open,high,low,close"):
        raise RuntimeError(f"Unexpected Stooq CSV payload for {symbol}")

    bars: List[Tuple[str, float, float, float, int]] = []
    for ln in lines[1:]:
        parts = ln.split(",")
        if len(parts) < 5:
            continue
        try:
            d = parts[0]
            h = float(parts[2])
            l = float(parts[3])
            c = float(parts[4])
            v = int(float(parts[5])) if len(parts) > 5 and parts[5] else 0
            bars.append((d, c, h, l, v))
        except ValueError:
            continue

    bars = bars[-260:]
    if len(bars) < 2:
        raise RuntimeError(f"Insufficient Stooq bars for {symbol}")

    closes = [b[1] for b in bars]
    volumes = [b[4] for b in bars]
    latest_date, latest_close, latest_high, latest_low, latest_vol = bars[-1]
    prev_close = bars[-2][1]

    pre_price, pre_change_pct = fetch_nasdaq_premarket(symbol, latest_close)

    prev_vols = [v for v in volumes[-21:-1] if v > 0]
    avg_vol_20 = (sum(prev_vols) / len(prev_vols)) if prev_vols else None
    vol_ratio = (latest_vol / avg_vol_20) if (avg_vol_20 and avg_vol_20 > 0) else None
    daily_change_pct = ((latest_close - prev_close) / prev_close * 100.0) if prev_close else 0.0

    return {
        "symbol": symbol,
        "source": "Stooq CSV",
        "latest_date": latest_date,
        "price": latest_close,
        "prev_close": prev_close,
        "daily_change_pct": daily_change_pct,
        "day_high": latest_high,
        "day_low": latest_low,
        "volume": latest_vol,
        "avg_vol_20": avg_vol_20,
        "vol_ratio": vol_ratio,
        "pre_price": pre_price,
        "pre_change_pct": pre_change_pct,
        "sma20": compute_sma(closes, 20),
        "sma50": compute_sma(closes, 50),
        "sma200": compute_sma(closes, 200),
        "rsi14": compute_rsi(closes, 14),
        "high_52w": max(b[2] for b in bars),
        "low_52w": min(b[3] for b in bars),
    }


def fetch_market_data_nasdaq(symbol: str) -> Dict[str, Any]:
    """Fetch 1-year daily OHLCV + live/premarket quote from Nasdaq's official public API."""
    headers = {
        "User-Agent": BROWSER_UA,
        "Accept": "application/json, text/plain, */*",
        "Origin": "https://www.nasdaq.com",
        "Referer": "https://www.nasdaq.com/",
    }
    from_date = (dt.datetime.now(dt.timezone.utc).date() - dt.timedelta(days=380)).isoformat()
    hist_url = (
        f"https://api.nasdaq.com/api/quote/{urllib.parse.quote(symbol)}/historical"
        f"?assetclass=stocks&fromdate={from_date}&limit=260"
    )
    raw = json.loads(http_get_bytes(hist_url, headers=headers, timeout=20).decode("utf-8"))
    rows = ((raw.get("data") or {}).get("tradesTable") or {}).get("rows") or []
    if len(rows) < 2:
        raise RuntimeError(f"Nasdaq historical API returned insufficient rows for {symbol}")

    def parse_num(s: str) -> float:
        return float(str(s).replace("$", "").replace(",", "").strip())

    # Nasdaq returns newest first; reverse to chronological order
    bars: List[Tuple[str, float, float, float, int]] = []
    for row in reversed(rows):
        try:
            # Date format MM/DD/YYYY -> YYYY-MM-DD
            m, d, y = row["date"].split("/")
            iso_d = f"{y}-{m.zfill(2)}-{d.zfill(2)}"
            c = parse_num(row["close"])
            h = parse_num(row["high"])
            l = parse_num(row["low"])
            v = int(parse_num(row["volume"])) if row.get("volume") and row["volume"] != "N/A" else 0
            bars.append((iso_d, c, h, l, v))
        except Exception:
            continue

    if len(bars) < 2:
        raise RuntimeError(f"Failed to parse Nasdaq bars for {symbol}")

    closes = [b[1] for b in bars]
    volumes = [b[4] for b in bars]
    latest_date, latest_close, latest_high, latest_low, latest_vol = bars[-1]
    prev_close = bars[-2][1]

    pre_price, pre_change_pct = fetch_nasdaq_premarket(symbol, latest_close)

    prev_vols = [v for v in volumes[-21:-1] if v > 0]
    avg_vol_20 = (sum(prev_vols) / len(prev_vols)) if prev_vols else None
    vol_ratio = (latest_vol / avg_vol_20) if (avg_vol_20 and avg_vol_20 > 0) else None
    daily_change_pct = ((latest_close - prev_close) / prev_close * 100.0) if prev_close else 0.0

    return {
        "symbol": symbol,
        "source": "Nasdaq API",
        "latest_date": latest_date,
        "price": latest_close,
        "prev_close": prev_close,
        "daily_change_pct": daily_change_pct,
        "day_high": latest_high,
        "day_low": latest_low,
        "volume": latest_vol,
        "avg_vol_20": avg_vol_20,
        "vol_ratio": vol_ratio,
        "pre_price": pre_price,
        "pre_change_pct": pre_change_pct,
        "sma20": compute_sma(closes, 20),
        "sma50": compute_sma(closes, 50),
        "sma200": compute_sma(closes, 200),
        "rsi14": compute_rsi(closes, 14),
        "high_52w": max(b[2] for b in bars),
        "low_52w": min(b[3] for b in bars),
    }


def fetch_market_data(symbol: str) -> Dict[str, Any]:
    """Try yfinance -> Nasdaq API -> Yahoo v8 -> Stooq CSV for maximum reliability on cloud runners."""
    errors: List[str] = []
    if yf is not None:
        try:
            return fetch_market_data_yfinance(symbol)
        except Exception as exc:
            errors.append(f"yfinance: {exc}")
    try:
        return fetch_market_data_nasdaq(symbol)
    except Exception as exc:
        errors.append(f"nasdaq: {exc}")
    try:
        return fetch_market_data_yahoo_v8(symbol)
    except Exception as exc:
        errors.append(f"yahoo_v8: {exc}")
    try:
        return fetch_market_data_stooq(symbol)
    except Exception as exc:
        errors.append(f"stooq: {exc}")
    raise RuntimeError(f"Failed to fetch market data for {symbol}: {'; '.join(errors)}")


def fetch_sec_filings(cik: str, lookback_days: int = 7) -> List[Dict[str, Any]]:
    """Query official SEC EDGAR submissions API for recent material filings."""
    cik_padded = cik.zfill(10)
    cik_int = str(int(cik))
    url = f"https://data.sec.gov/submissions/CIK{cik_padded}.json"
    sec_ua = os.environ.get("SEC_USER_AGENT") or USER_AGENT
    raw = json.loads(http_get_bytes(url, headers={"User-Agent": sec_ua}).decode("utf-8"))

    recent = raw.get("filings", {}).get("recent", {})
    forms = recent.get("form", [])
    dates = recent.get("filingDate", [])
    accessions = recent.get("accessionNumber", [])
    primary_docs = recent.get("primaryDocument", [])
    descriptions = recent.get("primaryDocDescription", [])
    items_list = recent.get("items", [])

    cutoff = dt.datetime.now(dt.timezone.utc).date() - dt.timedelta(days=lookback_days)
    interesting_forms = {"8-K", "8-K/A", "10-Q", "10-K", "4", "SC 13D", "SC 13D/A", "SC 13G", "SC 13G/A", "DEF 14A"}

    results: List[Dict[str, Any]] = []
    for i, form in enumerate(forms[:60]):
        if form not in interesting_forms:
            continue
        fdate_str = dates[i] if i < len(dates) else ""
        try:
            fdate = dt.date.fromisoformat(fdate_str)
        except ValueError:
            continue
        if fdate < cutoff:
            continue
        acc_clean = accessions[i].replace("-", "")
        doc = primary_docs[i] if i < len(primary_docs) else ""
        doc_url = f"https://www.sec.gov/Archives/edgar/data/{cik_int}/{acc_clean}/{doc}"
        desc = descriptions[i] if i < len(descriptions) else ""
        items = items_list[i] if i < len(items_list) else []
        results.append(
            {
                "form": form,
                "date": fdate_str,
                "description": desc or form,
                "items": items if isinstance(items, list) else ([items] if items else []),
                "url": doc_url,
            }
        )
        if len(results) >= 6:
            break
    return results


def fetch_google_news(query: str, lookback_hours: int = 48, limit: int = 5) -> List[Dict[str, Any]]:
    """Fetch recent news headlines via free Google News RSS."""
    encoded = urllib.parse.quote(query)
    url = f"https://news.google.com/rss/search?q={encoded}+when:2d&hl=en-US&gl=US&ceid=US:en"
    raw = http_get_bytes(url, headers={"User-Agent": BROWSER_UA})
    root = ET.fromstring(raw)

    cutoff = dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=lookback_hours)
    noise_phrases = (
        "stock price, news, quote",
        "stock price & news",
        "quote & history",
        "stock quote -",
    )
    items: List[Dict[str, Any]] = []
    for item in root.findall("./channel/item"):
        title = (item.findtext("title") or "").strip()
        if any(p in title.lower() for p in noise_phrases):
            continue
        link = (item.findtext("link") or "").strip()
        pub_str = (item.findtext("pubDate") or "").strip()
        source_el = item.find("source")
        source = source_el.text.strip() if (source_el is not None and source_el.text) else ""

        pub_dt = None
        if pub_str:
            try:
                pub_dt = email.utils.parsedate_to_datetime(pub_str)
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=dt.timezone.utc)
            except Exception:
                pub_dt = None

        if pub_dt and pub_dt < cutoff:
            continue

        items.append(
            {
                "title": title,
                "link": link,
                "source": source,
                "published": pub_dt.astimezone(dt.timezone(dt.timedelta(hours=8))).strftime("%m-%d %H:%M")
                if pub_dt
                else pub_str,
            }
        )
        if len(items) >= limit:
            break
    return items


def find_keyword_hits(texts: List[str], keywords: List[str]) -> List[str]:
    joined = " ".join(texts).lower()
    return [kw for kw in keywords if kw.lower() in joined]


def evaluate_flnc(
    cfg: Dict[str, Any],
    mkt: Dict[str, Any],
    filings: List[Dict[str, Any]],
    news: List[Dict[str, Any]],
) -> Dict[str, Any]:
    rules = cfg["rules"]
    ref_price = mkt["pre_price"] if mkt["pre_price"] is not None else mkt["price"]
    close_price = mkt["price"]
    vol = mkt["volume"]
    vol_ratio = mkt["vol_ratio"]
    daily_chg = mkt["daily_change_pct"]
    live_chg = mkt["pre_change_pct"] if (mkt["pre_price"] is not None and mkt["pre_change_pct"] is not None) else daily_chg
    phase_label = "盘前" if mkt["pre_price"] is not None else (mkt.get("session_label") or "最新交易日")
    flash_drop_pct = float(rules.get("flash_drop_pct", -7.0))
    flash_surge_pct = float(rules.get("flash_surge_pct", 8.0))
    is_flash_drop = live_chg <= flash_drop_pct
    is_flash_surge = live_chg >= flash_surge_pct

    signal = "WHITE"
    action_tag = "观望"
    action_advice = f"继续观望，暂不加仓（维持 ~{cfg['shares']} 股极轻观察仓）"
    headline = "保持轻仓观望（未触发加仓或风控条件）"
    reasons: List[str] = []
    checklist: List[Tuple[str, bool, str]] = []

    # Check SEC / news keyword catalysts
    text_pool = [f"{f['form']} {f['description']} {' '.join(f['items'])}" for f in filings] + [
        n["title"] for n in news
    ]
    pos_hits = find_keyword_hits(text_pool, cfg.get("positive_keywords", []))
    neg_hits = find_keyword_hits(text_pool, cfg.get("negative_keywords", []))
    recent_8k = [f for f in filings if f["form"].startswith("8-K")]

    # Condition 1: Risk breakdown (< $4.50)
    is_breakdown = ref_price < rules["risk_breakdown_price"]
    checklist.append(
        (
            f"风控底线：未跌破 ${rules['risk_breakdown_price']:.2f}",
            not is_breakdown,
            f"当前参考价 ${ref_price:.2f}",
        )
    )

    # Condition 2: Right-side breakout (>= $6.56 AND volume >= 15M)
    is_price_breakout = ref_price >= rules["breakout_price"]
    is_vol_breakout = vol >= rules["breakout_min_volume"]
    is_right_add = is_price_breakout and is_vol_breakout
    checklist.append(
        (
            f"右侧加仓：站稳 ${rules['breakout_price']:.2f} 且放量 ≥ {rules['breakout_min_volume']/1e6:.0f}M",
            is_right_add,
            f"价格 ${ref_price:.2f} / 成交量 {vol/1e6:.2f}M",
        )
    )

    # Condition 3: Left-side pullback stabilization ($4.50–$5.00 + shrinking vol or holding)
    in_pullback_zone = rules["pullback_zone_low"] <= ref_price <= rules["pullback_zone_high"]
    vol_shrinking = (vol_ratio is not None and vol_ratio <= rules["pullback_shrink_vol_ratio"]) or (
        daily_chg >= -1.5
    )
    is_left_add = in_pullback_zone and vol_shrinking
    checklist.append(
        (
            f"左侧企稳加仓：回踩 ${rules['pullback_zone_low']:.2f}-${rules['pullback_zone_high']:.2f} 且缩量止跌",
            is_left_add,
            f"价格 ${ref_price:.2f} / 量比 {vol_ratio:.2f}x" if vol_ratio else f"价格 ${ref_price:.2f}",
        )
    )

    # Condition 4: Fundamental 8-K catalyst
    has_material_8k = len(recent_8k) > 0
    checklist.append(
        (
            f"基本面硬催化：近7日新发 SEC 8-K（盯 {rules['covenant_deadline']} 契约展期 / FY27 指引）",
            has_material_8k,
            f"近7日 {len(recent_8k)} 份 8-K" + (f"；命中关键词: {', '.join(pos_hits[:4])}" if pos_hits else ""),
        )
    )

    # Determine final priority signal & concrete action advice
    if is_breakdown:
        signal = "RED"
        action_tag = "建议出清/止损"
        action_advice = f"建议出清止损（或锁死极轻仓位，绝不加仓摊平）——已有效跌破 ${rules['risk_breakdown_price']:.2f} 防守线"
        headline = f"触发风控预警：跌破 ${rules['risk_breakdown_price']:.2f}（切勿越跌越补！）"
        reasons.append(f"当前价格 ${ref_price:.2f} 已跌破 ${rules['risk_breakdown_price']:.2f} 关键防线。")
    elif is_flash_drop:
        signal = "RED"
        action_tag = "建议暂停加仓/准备出清"
        action_advice = f"暂停加仓，盯紧 ${rules['risk_breakdown_price']:.2f} 支撑——若有效跌破建议直接出清止损，切勿接飞刀"
        headline = f"盘前/开盘急杀预警：{phase_label}大跌 {live_chg:+.2f}%（当前 ${ref_price:.2f}）"
        reasons.append(f"{phase_label}跌幅触发 {flash_drop_pct:.1f}% 急杀预警线，请立即检查是否出现突发利空，切勿盲目接飞刀。")
    if neg_hits and has_material_8k:
        signal = "RED"
        action_tag = "建议出清/避险"
        action_advice = "建议核验 SEC 8-K 原文后优先出清避险，切勿在基本面恶化时加仓"
        headline = "触发基本面风控预警：检测到负面 8-K / 关键词"
        reasons.append(f"公告/新闻命中风险关键词：{', '.join(neg_hits)}，请立即核验 SEC 8-K 原文。")

    if signal != "RED":
        if is_right_add:
            signal = "GREEN"
            action_tag = "建议加仓"
            action_advice = f"建议右侧小步加仓（放量突破 ${rules['breakout_price']:.2f} 确认，建议以 $6.00 作为止损防守位）"
            headline = f"触发右侧加仓评估：放量突破 ${rules['breakout_price']:.2f}"
            reasons.append(
                f"参考价 ${ref_price:.2f} 站上 ${rules['breakout_price']:.2f} 且成交量达 {vol/1e6:.2f}M（≥15M），可评估右侧加仓。"
            )
        elif is_left_add:
            signal = "GREEN"
            action_tag = "建议低吸加仓"
            action_advice = f"建议左侧轻仓分批低吸加仓，严格以跌破 ${rules['risk_breakdown_price']:.2f} 止损"
            headline = f"触发左侧企稳加仓评估：回踩 ${rules['pullback_zone_low']:.2f}-${rules['pullback_zone_high']:.2f} 企稳"
            reasons.append(
                f"回踩至目标企稳区（${ref_price:.2f}）且量能可控，可评估小步试探加仓，严格以 ${rules['risk_breakdown_price']:.2f} 为止损。"
            )
        elif has_material_8k and any(k in pos_hits for k in ("covenant", "revolving", "credit facility", "amendment", "guidance")):
            signal = "GREEN"
            action_tag = "核验利好后加仓"
            action_advice = "请先点击下方 SEC 8-K 确认银团契约展期或 FY27 指引落地，确认利好后可择机加仓"
            headline = "触发基本面催化提醒：检测到银团契约 / 指引相关 8-K"
            reasons.append(f"近 7 日存在 8-K 且命中关键词（{', '.join(pos_hits[:5])}），请点击下方 SEC 链接确认契约展期或 FY27 指引是否落地。")
        elif is_flash_surge and phase_label in ("盘前", "盘中实时"):
            signal = "GREEN"
            action_tag = "持有/盯突破加仓"
            action_advice = f"暂勿盲目追高：已有 ~{cfg['shares']} 股继续持有，等放量站稳 ${rules['breakout_price']:.2f} 再加仓（若冲高遇阻可先出半仓锁利）"
            headline = f"盘前/开盘急拉异动：{phase_label}大涨 {live_chg:+.2f}%（当前 ${ref_price:.2f}）"
            reasons.append(f"{phase_label}涨幅触发 +{flash_surge_pct:.1f}% 急拉提醒，重点盯盘观察是否放量冲击 ${rules['breakout_price']:.2f}。")
        elif ref_price >= rules["resistance_low"]:
            signal = "YELLOW"
            action_tag = "观望/不追高"
            action_advice = f"建议观望不动（不追高）：已有 ~{cfg['shares']} 股继续拿，等放量站稳 ${rules['breakout_price']:.2f} 再考虑加仓"
            headline = f"处于 50 日线阻力区（${rules['resistance_low']:.2f}-${rules['breakout_price']:.2f}），观察是否放量突破"
            reasons.append(
                f"当前价 ${ref_price:.2f}，最新成交量 {vol/1e6:.2f}M，尚未达到 15M 放量突破 ${rules['breakout_price']:.2f} 的右侧加仓标准。"
            )
        else:
            reasons.append(
                f"当前价 ${close_price:.2f} 位于中性震荡区间，继续保持 ~{cfg['shares']} 股极轻观察仓，等待银团契约展期（截止 {rules['covenant_deadline']}）或明确量价信号。"
            )

    return {
        "signal": signal,
        "urgent": signal in ("RED", "GREEN"),
        "action_tag": action_tag,
        "action_advice": action_advice,
        "headline": headline,
        "reasons": reasons,
        "checklist": checklist,
        "pos_hits": pos_hits,
        "neg_hits": neg_hits,
    }


def evaluate_tsla(
    cfg: Dict[str, Any],
    mkt: Dict[str, Any],
    filings: List[Dict[str, Any]],
    news: List[Dict[str, Any]],
) -> Dict[str, Any]:
    rules = cfg["rules"]
    ref_price = mkt["pre_price"] if mkt["pre_price"] is not None else mkt["price"]
    avg_cost = float(cfg["avg_cost"])
    shares = int(cfg["shares"])
    pnl_pct = (ref_price - avg_cost) / avg_cost * 100.0
    pnl_usd = (ref_price - avg_cost) * shares
    rsi = mkt["rsi14"]
    live_chg = (
        mkt["pre_change_pct"]
        if (mkt["pre_price"] is not None and mkt["pre_change_pct"] is not None)
        else mkt["daily_change_pct"]
    )
    phase_label = "盘前" if mkt["pre_price"] is not None else (mkt.get("session_label") or "最新交易日")
    flash_drop_pct = float(rules.get("flash_drop_pct", -4.0))
    flash_surge_pct = float(rules.get("flash_surge_pct", 5.0))
    is_flash_drop = live_chg <= flash_drop_pct
    is_flash_surge = live_chg >= flash_surge_pct

    signal = "WHITE"
    action_tag = "持有"
    action_advice = "继续持有，暂不操作（80 股中长线底仓 + 20 股短线按原计划持有）"
    headline = f"正常持有（均价 ${avg_cost:.0f}，浮盈 {pnl_pct:+.2f}% / {pnl_usd:+,.0f} 美元）"
    reasons: List[str] = []
    checklist: List[Tuple[str, bool, str]] = []

    text_pool = [f"{f['form']} {f['description']}" for f in filings] + [n["title"] for n in news]
    pos_hits = find_keyword_hits(text_pool, cfg.get("positive_keywords", []))
    neg_hits = find_keyword_hits(text_pool, cfg.get("negative_keywords", []))

    checklist.append(
        (
            f"趋势防守线：守稳 ${rules['risk_breakdown_price']:.0f}（50/200日均线带）",
            ref_price >= rules["risk_breakdown_price"],
            f"当前参考价 ${ref_price:.2f}（距离 {(ref_price - rules['risk_breakdown_price'])/rules['risk_breakdown_price']*100:+.1f}%）",
        )
    )
    checklist.append(
        (
            f"短线20股第一止盈区：≥ ${rules['tp1_price']:.0f}",
            ref_price >= rules["tp1_price"],
            f"距离 ${rules['tp1_price']:.0f} 还有 {(rules['tp1_price'] - ref_price)/ref_price*100:+.1f}%",
        )
    )
    checklist.append(
        (
            f"短线20股第二止盈区：≥ ${rules['tp2_price']:.0f}",
            ref_price >= rules["tp2_price"],
            f"距离 ${rules['tp2_price']:.0f} 还有 {(rules['tp2_price'] - ref_price)/ref_price*100:+.1f}%",
        )
    )
    checklist.append(
        (
            f"短线超买监测：RSI(14) > {rules['rsi_overbought']:.0f}",
            bool(rsi is not None and rsi > rules["rsi_overbought"]),
            f"当前 RSI(14) = {rsi:.1f}" if rsi is not None else "暂无 RSI 数据",
        )
    )

    if ref_price < rules["risk_breakdown_price"]:
        signal = "RED"
        action_tag = "建议出清短线/减仓"
        action_advice = f"建议出清 20 股短线仓，并评估减持部分底仓控制回撤（已跌破 ${rules['risk_breakdown_price']:.0f} 均线强支撑）"
        headline = f"触发趋势风控预警：跌破 ${rules['risk_breakdown_price']:.0f} 均线强支撑"
        reasons.append(f"参考价 ${ref_price:.2f} 跌破 ${rules['risk_breakdown_price']:.0f}（50/200日均线带），建议评估减仓控制回撤。")
    elif is_flash_drop:
        signal = "RED"
        action_tag = "建议先出清短线避险"
        action_advice = f"盘前/开盘剧烈急杀（{live_chg:+.2f}%）：建议优先出清 20 股短线仓锁定利润或避险；80 股底仓以 ${rules['risk_breakdown_price']:.0f} 为防守线"
        headline = f"盘前/开盘急杀预警：{phase_label}大跌 {live_chg:+.2f}%（当前 ${ref_price:.2f}，浮盈 {pnl_pct:+.1f}%）"
        reasons.append(f"{phase_label}跌幅触发 {flash_drop_pct:.1f}% 异动急杀预警，请立即关注是否需要先保护 20 股短线利润或评估事件风险。")
    elif ref_price >= rules["tp2_price"]:
        signal = "GREEN"
        action_tag = "建议卖出剩余短线仓"
        action_advice = f"建议出清剩余 10 股短线仓兑现波段利润（已破 ${rules['tp2_price']:.0f}），保留 80 股中长线底仓"
        headline = f"触发短线第二止盈信号：突破 ${rules['tp2_price']:.0f}（可评估出掉剩余 10 股短线仓）"
        reasons.append(f"参考价 ${ref_price:.2f} 已进入 ${rules['tp2_price']:.0f}+ 前高压力区，对应均价浮盈 {pnl_pct:+.1f}%，可兑现剩余短线仓位，保留 80 股底仓。")
    elif ref_price >= rules["tp1_price"]:
        signal = "GREEN"
        action_tag = "建议卖10股短线止盈"
        action_advice = f"建议卖出 10 股短线仓锁定第一波利润（摊薄整体成本），剩余 10 股短线 + 80 股底仓继续持有"
        headline = f"触发短线第一止盈信号：突破 ${rules['tp1_price']:.0f}（可评估先出 10 股短线仓）"
        reasons.append(f"参考价 ${ref_price:.2f} 到达短线第一目标位（浮盈 {pnl_pct:+.1f}%），建议评估落袋 10 股短线仓以摊低整手成本。")
    elif is_flash_surge and phase_label in ("盘前", "盘中实时"):
        signal = "GREEN"
        action_tag = "准备分批止盈短线"
        action_advice = f"建议提前在 ${rules['tp1_price']:.0f}-${rules['tp1_price']+5:.0f} 挂单卖出 10 股短线仓止盈，80 股底仓不动"
        headline = f"盘前/开盘急拉异动：{phase_label}大涨 {live_chg:+.2f}%（当前 ${ref_price:.2f}，浮盈 {pnl_pct:+.1f}%）"
        reasons.append(f"{phase_label}涨幅触发 +{flash_surge_pct:.1f}% 急拉提醒，可提前准备短线 20 股在 ${rules['tp1_price']:.0f}+ 分批止盈。")
    elif rules["dip_support_low"] <= ref_price < rules["trailing_stop_low"]:
        signal = "YELLOW"
        action_tag = "评估低吸/守380"
        action_advice = f"若核心逻辑未破可评估低吸买回短线波段仓；若放量跌破 ${rules['risk_breakdown_price']:.0f} 则转防守减仓"
        headline = f"进入均线支撑低吸观察区（${rules['dip_support_low']:.0f}-${rules['trailing_stop_low']:.0f}）"
        reasons.append(f"回踩至 ${ref_price:.2f}（逼近 50/200 日均线支撑），若 SpaceX/核心逻辑未破，可评估是否接回短线波段仓。")
    elif rules["trailing_stop_low"] <= ref_price <= rules["trailing_stop_high"]:
        signal = "YELLOW"
        action_tag = "短线准备保本出清"
        action_advice = "短线 20 股进入移动保本区：若跌破 $400 建议先出清短线仓保住利润，80 股底仓继续拿"
        headline = f"触及短线移动止盈观察区（${rules['trailing_stop_low']:.0f}-${rules['trailing_stop_high']:.0f}）"
        reasons.append(f"当前价 ${ref_price:.2f} 接近 $400 整数防线，关注短线 20 股利润保护，80 股底仓可继续观察。")
    else:
        reasons.append(f"当前价 ${ref_price:.2f} 处于正常多头区间（$408-$450），80 股底仓与 20 股短线均按原计划持有。")

    if rsi is not None and rsi > rules["rsi_overbought"]:
        reasons.append(f"短线提示：日线 RSI(14) 达 {rsi:.1f}（超买区），注意事件前后高波动回踩风险。")
    if neg_hits:
        reasons.append(f"新闻风险词提示：{', '.join(neg_hits)}，请留意下方最新动态。")

    return {
        "signal": signal,
        "urgent": signal in ("RED", "GREEN", "YELLOW"),
        "action_tag": action_tag,
        "action_advice": action_advice,
        "headline": headline,
        "reasons": reasons,
        "checklist": checklist,
        "pnl_pct": pnl_pct,
        "pnl_usd": pnl_usd,
        "pos_hits": pos_hits,
        "neg_hits": neg_hits,
    }


def fmt_num(val: Optional[float], prefix: str = "$", decimals: int = 2) -> str:
    if val is None:
        return "N/A"
    return f"{prefix}{val:,.{decimals}f}"


def fmt_vol(vol: Optional[float]) -> str:
    if vol is None:
        return "N/A"
    if vol >= 1_000_000:
        return f"{vol / 1_000_000:.2f}M"
    if vol >= 1_000:
        return f"{vol / 1_000:.1f}K"
    return str(int(vol))


def build_email_content(
    run_time_cst: str,
    reports: Dict[str, Dict[str, Any]],
    alert_only: bool = False,
) -> Tuple[str, str, str]:
    """Return (subject, plain_text, html_body)."""
    flnc_r = reports["FLNC"]
    tsla_r = reports["TSLA"]

    top_sev = max(
        (flnc_r["eval"]["signal"], tsla_r["eval"]["signal"]),
        key=lambda s: SEVERITY_RANK[s],
    )
    top_meta = SEVERITY_META[top_sev]

    flnc_p = flnc_r["mkt"]["pre_price"] or flnc_r["mkt"]["price"]
    tsla_p = tsla_r["mkt"]["pre_price"] or tsla_r["mkt"]["price"]
    flnc_act = flnc_r["eval"]["action_tag"]
    tsla_act = tsla_r["eval"]["action_tag"]
    mode_prefix = "🚨盘中急报·" if alert_only else ""
    mode_title = "美股开盘异动急报" if alert_only else "美股盘前监控"
    subject = (
        f"【{mode_prefix}{top_meta['emoji']}{top_meta['tag']}】"
        f"FLNC ${flnc_p:.2f}({flnc_act}) | TSLA ${tsla_p:.2f}({tsla_act}) — {mode_title}"
    )

    # Plain-text version
    plain_lines = [
        f"美股盘前监控简报 | 运行时间: {run_time_cst} (北京时间)",
        "=" * 56,
    ]
    for sym in ("FLNC", "TSLA"):
        r = reports[sym]
        m = r["mkt"]
        ev = r["eval"]
        em = SEVERITY_META[ev["signal"]]["emoji"]
        pre_txt = (
            f" | 盘前: ${m['pre_price']:.2f} ({m['pre_change_pct']:+.2f}%)"
            if m["pre_price"] is not None
            else ""
        )
        plain_lines.append(f"\n{em} {sym} ({r['cfg']['name']}) — {ev['headline']}")
        plain_lines.append(f"   📌 操作建议：{ev['action_advice']}")
        plain_lines.append(
            f"   昨收({m['latest_date']}): ${m['price']:.2f} ({m['daily_change_pct']:+.2f}%){pre_txt}"
        )
        plain_lines.append(
            f"   成交量: {fmt_vol(m['volume'])} (20日均量 {fmt_vol(m['avg_vol_20'])}) | "
            f"SMA20/50/200: {fmt_num(m['sma20'])}/{fmt_num(m['sma50'])}/{fmt_num(m['sma200'])} | "
            f"RSI(14): {m['rsi14']:.1f}" if m["rsi14"] is not None else ""
        )
        for reason in ev["reasons"]:
            plain_lines.append(f"   - {reason}")
        if r["filings"]:
            plain_lines.append("   [近7日 SEC 公告]")
            for f in r["filings"][:3]:
                plain_lines.append(f"     * {f['date']} [{f['form']}] {f['description']} -> {f['url']}")
        if r["news"]:
            plain_lines.append("   [近期新闻]")
            for n in r["news"][:4]:
                plain_lines.append(f"     * ({n['published']}) {n['title']} -> {n['link']}")

    plain_lines.append("\n免责声明：本邮件基于公开市场数据与预设规则自动生成，仅供决策参考，不构成个性化投资建议。")
    plain_text = "\n".join(plain_lines)

    # HTML version (clean, mobile-first layout)
    sections_html: List[str] = []
    for sym in ("FLNC", "TSLA"):
        r = reports[sym]
        m = r["mkt"]
        ev = r["eval"]
        meta = SEVERITY_META[ev["signal"]]
        pre_badge = (
            f"<span style='color:#0F172A;font-weight:600;'>盘前 ${m['pre_price']:.2f} ({m['pre_change_pct']:+.2f}%)</span>"
            if m["pre_price"] is not None
            else "<span style='color:#64748B;'>盘前暂无最新成交</span>"
        )
        pnl_row = ""
        if sym == "TSLA":
            pnl_color = "#059669" if ev["pnl_usd"] >= 0 else "#DC2626"
            pnl_row = (
                f"<tr><td style='padding:6px 0;color:#64748B;'>持仓浮盈（100股 @ $395）</td>"
                f"<td style='padding:6px 0;text-align:right;font-weight:700;color:{pnl_color};'>"
                f"{ev['pnl_pct']:+.2f}% (${ev['pnl_usd']:+,.0f})</td></tr>"
            )

        vol_ratio_txt = f"（{m['vol_ratio']:.2f}x 均量）" if m["vol_ratio"] is not None else ""
        rsi_txt = f"{m['rsi14']:.1f}" if m["rsi14"] is not None else "N/A"
        chg_color = "#059669" if m["daily_change_pct"] >= 0 else "#DC2626"

        reasons_html = "".join(
            f"<li style='margin:4px 0;color:#1E293B;'>{html.escape(x)}</li>" for x in ev["reasons"]
        )
        checklist_html = "".join(
            f"<tr>"
            f"<td style='padding:5px 6px;border-bottom:1px solid #F1F5F9;font-size:13px;'>"
            f"{'✅' if ok else '⬜'} {html.escape(label)}</td>"
            f"<td style='padding:5px 6px;border-bottom:1px solid #F1F5F9;text-align:right;font-size:12px;color:#475569;'>"
            f"{html.escape(detail)}</td>"
            f"</tr>"
            for label, ok, detail in ev["checklist"]
        )

        if r["filings"]:
            sec_html = "".join(
                f"<li style='margin:4px 0;font-size:13px;'>"
                f"<span style='color:#64748B;'>{html.escape(f['date'])}</span> "
                f"<strong>[{html.escape(f['form'])}]</strong> "
                f"<a href='{html.escape(f['url'])}' style='color:#2563EB;text-decoration:none;'>"
                f"{html.escape(f['description'])}</a></li>"
                for f in r["filings"][:4]
            )
        else:
            sec_html = "<li style='color:#94A3B8;font-size:13px;'>近 7 日无重要 SEC 公告（8-K / 10-Q / Form 4）</li>"

        if r["news"]:
            news_html = "".join(
                f"<li style='margin:5px 0;font-size:13px;'>"
                f"<span style='color:#64748B;'>[{html.escape(n['published'])}]</span> "
                f"<a href='{html.escape(n['link'])}' style='color:#0F172A;text-decoration:none;'>"
                f"{html.escape(n['title'])}</a></li>"
                for n in r["news"][:4]
            )
        else:
            news_html = "<li style='color:#94A3B8;font-size:13px;'>近 48 小时无新增重点新闻</li>"

        sections_html.append(
            f"""
            <div style="border:1px solid #E2E8F0;border-radius:12px;margin-bottom:18px;overflow:hidden;background:#FFFFFF;">
              <div style="background:{meta['bg']};border-left:5px solid {meta['border']};padding:14px 16px;">
                <div style="font-size:12px;color:#64748B;margin-bottom:4px;">{html.escape(sym)} · {html.escape(r['cfg']['name'])} · {html.escape(r['cfg']['role'])}</div>
                <div style="font-size:16px;font-weight:700;color:{meta['text']};">{meta['emoji']} {html.escape(ev['headline'])}</div>
                <div style="margin-top:8px;padding:8px 10px;background:#FFFFFF;border-radius:8px;border:1px solid {meta['border']};font-size:13px;font-weight:700;color:{meta['text']};">
                  📌 操作建议：{html.escape(ev['action_advice'])}
                </div>
              </div>
              <div style="padding:14px 16px;">
                <table style="width:100%;border-collapse:collapse;font-size:14px;margin-bottom:10px;">
                  <tr>
                    <td style="padding:6px 0;color:#64748B;">最近收盘（{html.escape(m['latest_date'])}）</td>
                    <td style="padding:6px 0;text-align:right;font-weight:700;color:#0F172A;">
                      ${m['price']:.2f} <span style="color:{chg_color};">({m['daily_change_pct']:+.2f}%)</span>
                    </td>
                  </tr>
                  <tr>
                    <td style="padding:6px 0;color:#64748B;">美股盘前</td>
                    <td style="padding:6px 0;text-align:right;">{pre_badge}</td>
                  </tr>
                  {pnl_row}
                  <tr>
                    <td style="padding:6px 0;color:#64748B;">成交量 / 20日均量</td>
                    <td style="padding:6px 0;text-align:right;color:#0F172A;">{fmt_vol(m['volume'])} / {fmt_vol(m['avg_vol_20'])} {vol_ratio_txt}</td>
                  </tr>
                  <tr>
                    <td style="padding:6px 0;color:#64748B;">SMA 20 / 50 / 200</td>
                    <td style="padding:6px 0;text-align:right;color:#0F172A;">{fmt_num(m['sma20'])} / {fmt_num(m['sma50'])} / {fmt_num(m['sma200'])}</td>
                  </tr>
                  <tr>
                    <td style="padding:6px 0;color:#64748B;">RSI(14) / 52周区间</td>
                    <td style="padding:6px 0;text-align:right;color:#0F172A;">{rsi_txt} &nbsp;|&nbsp; {fmt_num(m['low_52w'])} - {fmt_num(m['high_52w'])}</td>
                  </tr>
                </table>

                <div style="font-size:13px;font-weight:700;color:#334155;margin:12px 0 6px;">信号解读</div>
                <ul style="margin:0 0 12px 18px;padding:0;font-size:13px;">{reasons_html}</ul>

                <div style="font-size:13px;font-weight:700;color:#334155;margin:12px 0 6px;">规则触发核对表</div>
                <table style="width:100%;border-collapse:collapse;margin-bottom:12px;">{checklist_html}</table>

                <div style="font-size:13px;font-weight:700;color:#334155;margin:12px 0 6px;">近 7 日 SEC 官方公告</div>
                <ul style="margin:0 0 12px 18px;padding:0;">{sec_html}</ul>

                <div style="font-size:13px;font-weight:700;color:#334155;margin:12px 0 6px;">近 48 小时重点新闻</div>
                <ul style="margin:0 0 4px 18px;padding:0;">{news_html}</ul>
              </div>
            </div>
            """
        )

    html_body = f"""<!DOCTYPE html>
<html lang="zh-CN">
<head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"></head>
<body style="margin:0;padding:16px;background:#F1F5F9;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,'PingFang SC','Microsoft YaHei',sans-serif;">
  <div style="max-width:680px;margin:0 auto;">
    <div style="background:#0F172A;color:#F8FAFC;padding:16px 20px;border-radius:12px;margin-bottom:16px;">
      <div style="font-size:18px;font-weight:700;">TSLA &amp; FLNC 美股盘前监控简报</div>
      <div style="font-size:12px;color:#94A3B8;margin-top:4px;">运行时间：{html.escape(run_time_cst)}（北京时间）· GitHub Actions 云端自动推送</div>
    </div>
    {''.join(sections_html)}
    <div style="text-align:center;font-size:12px;color:#94A3B8;padding:8px 0;">
      本简报基于公开行情、SEC EDGAR 官方公告与预设规则自动生成，仅供决策参考，不构成个性化投资建议。
    </div>
  </div>
</body>
</html>"""
    return subject, plain_text, html_body


def infer_smtp_host_port(smtp_user: str) -> Tuple[str, int]:
    domain = smtp_user.split("@")[-1].lower().strip()
    presets = {
        "gmail.com": ("smtp.gmail.com", 465),
        "qq.com": ("smtp.qq.com", 465),
        "foxmail.com": ("smtp.qq.com", 465),
        "163.com": ("smtp.163.com", 465),
        "126.com": ("smtp.126.com", 465),
        "outlook.com": ("smtp.office365.com", 587),
        "hotmail.com": ("smtp.office365.com", 587),
        "icloud.com": ("smtp.mail.me.com", 587),
    }
    if domain in presets:
        return presets[domain]
    raise RuntimeError(
        f"Unknown email provider '{domain}'. Please explicitly set SMTP_HOST and SMTP_PORT secrets."
    )


def send_email(subject: str, plain_text: str, html_body: str) -> None:
    smtp_user = os.environ.get("SMTP_USER", "").strip()
    smtp_pass = os.environ.get("SMTP_PASS", "").strip()
    mail_to = os.environ.get("MAIL_TO", "").strip() or smtp_user
    if not smtp_user or not smtp_pass:
        raise RuntimeError("Missing SMTP_USER or SMTP_PASS environment variables.")

    smtp_host = os.environ.get("SMTP_HOST", "").strip()
    smtp_port_str = os.environ.get("SMTP_PORT", "").strip()
    if not smtp_host or not smtp_port_str:
        inferred_host, inferred_port = infer_smtp_host_port(smtp_user)
        smtp_host = smtp_host or inferred_host
        smtp_port = int(smtp_port_str) if smtp_port_str else inferred_port
    else:
        smtp_port = int(smtp_port_str)

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = smtp_user
    msg["To"] = mail_to
    msg.attach(MIMEText(plain_text, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    recipients = [addr.strip() for addr in mail_to.split(",") if addr.strip()]
    context = build_ssl_context()

    if smtp_port == 465:
        with smtplib.SMTP_SSL(smtp_host, smtp_port, context=context, timeout=30) as server:
            server.login(smtp_user, smtp_pass)
            server.sendmail(smtp_user, recipients, msg.as_string())
    else:
        with smtplib.SMTP(smtp_host, smtp_port, timeout=30) as server:
            server.ehlo()
            server.starttls(context=context)
            server.ehlo()
            server.login(smtp_user, smtp_pass)
            server.sendmail(smtp_user, recipients, msg.as_string())
    print(f"[OK] Email sent to {mail_to} via {smtp_host}:{smtp_port}")


def main() -> int:
    parser = argparse.ArgumentParser(description="TSLA & FLNC Cloud Stock Monitor")
    parser.add_argument("--config", default=str(Path(__file__).with_name("config.json")))
    parser.add_argument("--dry-run", action="store_true", help="Print report and save preview HTML without emailing")
    parser.add_argument("--alert-only", action="store_true", help="Only send email if an urgent alert/action signal triggers")
    parser.add_argument("--preview-html", default="", help="Optional path to save rendered HTML preview")
    args = parser.parse_args()

    cfg = json.loads(Path(args.config).read_text(encoding="utf-8"))
    cst_tz = dt.timezone(dt.timedelta(hours=8))
    run_time_cst = dt.datetime.now(cst_tz).strftime("%Y-%m-%d %H:%M")

    reports: Dict[str, Dict[str, Any]] = {}
    for sym, scfg in cfg["stocks"].items():
        print(f"[INFO] Fetching data for {sym}...")
        mkt = fetch_market_data(sym)

        try:
            filings = fetch_sec_filings(scfg["cik"], lookback_days=cfg.get("sec_lookback_days", 7))
        except Exception as exc:
            print(f"[WARN] SEC fetch failed for {sym}: {exc}", file=sys.stderr)
            filings = []

        try:
            news = fetch_google_news(scfg["news_query"], lookback_hours=cfg.get("news_lookback_hours", 48))
        except Exception as exc:
            print(f"[WARN] News fetch failed for {sym}: {exc}", file=sys.stderr)
            news = []

        ev = evaluate_flnc(scfg, mkt, filings, news) if sym == "FLNC" else evaluate_tsla(scfg, mkt, filings, news)
        reports[sym] = {"cfg": scfg, "mkt": mkt, "filings": filings, "news": news, "eval": ev}

    subject, plain_text, html_body = build_email_content(run_time_cst, reports, alert_only=args.alert_only)
    print("\n" + "=" * 60)
    print("SUBJECT:", subject)
    print("=" * 60)
    print(plain_text)

    if args.preview_html:
        Path(args.preview_html).write_text(html_body, encoding="utf-8")
        print(f"\n[OK] Saved HTML preview to {args.preview_html}")

    if args.dry_run:
        print("\n[DRY-RUN] Skipped sending email.")
        return 0

    urgent_triggered = any(reports[s]["eval"].get("urgent", False) for s in reports)
    if args.alert_only:
        if urgent_triggered:
            send_email(subject, plain_text, html_body)
        else:
            print("[ALERT-ONLY] No urgent signal triggered; skipped sending email.")
        return 0

    always_send = cfg.get("always_send_email", True)
    triggered = any(reports[s]["eval"]["signal"] != "WHITE" for s in reports)
    if always_send or triggered:
        send_email(subject, plain_text, html_body)
    else:
        print("[INFO] No alert signal triggered and always_send_email=false; skipped email.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
