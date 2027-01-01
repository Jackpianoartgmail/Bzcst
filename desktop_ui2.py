import csv
import json
import math
import os
import queue
import shutil
import socket
import sqlite3
import statistics
import subprocess
import threading
import time
import tkinter as tk
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
from bisect import bisect_left, bisect_right
from contextlib import contextmanager
from datetime import datetime
from pathlib import Path
from tkinter import messagebox, ttk

HIT_VIEWERS = 100
HIT_ODDS = 1000             # rarity odds needed for the hit sound, growing or not
AVATAR_TIMEOUT_SECONDS = 5
AVATAR_MAX_BYTES = 2_000_000
AVATAR_DISPLAY_SIZE = 220
AVATAR_URL_KEYS = (
    "avatar_larger", "avatar_medium", "avatar_thumb", "avatar",
    "profile_pic", "profile_picture", "profile_image", "picture",
    "image_url", "image", "cover", "thumbnail", "thumb", "icon",
)
DEFAULT_REFRESH_SECONDS = 15
MIN_REFRESH_SECONDS = 0
# Wait after a failed pull, so a broken backend is not hammered.
RETRY_BACKOFF_SECONDS = 15
FRIEND_SOUND_NAME = "friend.mp3"
HIT_SOUND_NAME = "hit.mp3"
SURGE_SOUND_NAME = "surge.mp3"
EMOJI_SOUND_NAME = "emoji.mp3"
CUTOFF_AGE_SECONDS = 420
CUTOFF_TOP_N = 3
OPENED_STREAM_DEMOTION_SECONDS = 180
PREVIOUSLY_WATCHED_SECONDS = 600
SOURCE_TIKTOK = "TikTok"
SOURCE_BUZZCAST = "BuzzCast Latest"
SOURCES = (SOURCE_BUZZCAST, SOURCE_TIKTOK)
HISTORY_BUZZCAST_DB = "history.sqlite3"
HISTORY_TIKTOK_DB = "history_tiktok.sqlite3"
# Friends and blocks live in their own file so history writes never lock them.
FRIENDS_DB = "friends.sqlite3"
VIEW_RISING = "Rising / Early Breakout"
MAX_PAGES = "10"
MILESTONES = (100, 250, 500, 1000, 2500, 5000, 10000)
SESSION_GAP_SECONDS = 1800
SAME_START_GAP_SECONDS = 21600
COVERAGE_GAP_SECONDS = 600
FOLLOWUP_SECONDS = 1800
EARLY_AGE_SECONDS = 600
BASELINE_VERSION = 2
BASELINE_DAYS = 30
# Baselines are built once at launch from a frozen snapshot of the database
# and never adjusted while the app runs. Data collected during this run is
# still written to the DB; it joins the baseline on the next launch.
BASELINE_PRIME_MAX_AGE_SECONDS = 3600
R2_AGE_BUCKETS = (0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 30, 45, 60, 90, 150, 240)
MIN_ACCELERATION_AGE_SECONDS = 60
# Outcome bookkeeping is throttled so it does not delay the next pull.
OUTCOME_INTERVAL_SECONDS = 300
OUTCOME_BATCH = 25
MIN_SUPPORT = 20
SURGE_MIN_ODDS = 10
SURGE_HOLD_SECONDS = 60
RARITY_GREY = "#b7bac4"
RARITY_BLUE = "#53c8ff"
RARITY_GOLD = "#ffc857"
RARITY_CORAL = "#ff5c7a"
RARITY_VIOLET = "#d35aff"
RARITY_CYAN = "#2fd4e0"
EARLY_ROCKET_BG = "#1e3a28"
FRIEND_FLASH_BG_ON = "#5fe37a"
FRIEND_FLASH_BG_OFF = "#191a21"
FRIEND_FLASH_TICKS = 12
FRIEND_FLASH_INTERVAL_MS = 250
RARITY_TAG_BY_COLOR = {
    RARITY_GREY: "rarity_muted",
    RARITY_BLUE: "rarity_blue",
    RARITY_GOLD: "rarity_gold",
    RARITY_CORAL: "rarity_coral",
    RARITY_VIOLET: "rarity_violet",
    RARITY_CYAN: "rarity_cyan",
}
RARITY_LABELS = {
    "level": "audience level",
    "velocity": "velocity",
    "acceleration": "acceleration",
    "milestone": "milestone timing",
}
_R2_LOG_LOCK = threading.Lock()
ALERT_COOLDOWN_SECONDS = 600
RISING_MIN_VPM = 10
RISING_MIN_GAIN = 30
ROCKET_MIN_VIEWERS = 50
PROVISIONAL_ROCKET_VIEWERS = 200
PROVISIONAL_ROCKET_AGE = 300
STATS_BRACKETS = ("Absolute", "1-shot", "0-5m", "5-15m", "15-60m", "60m+")
# Blacklist copied from Ardebug.py. Case-sensitive substring match. BuzzCast only.
BLACKLISTED_WORDS = [
    "Grupo", "Priv", "Private", "private", "priv", "Pv", "pv", "PV",
    "INDIVIDUAL", "Individual", "GRUPO", "gifts", "Gifts", "rosa",
    "Rosa", "Foto", "FOTO", "SIGO", "Gift", "gift", "=", "grp", "vip",
    "VIP", "Vip", "rose", "Rose", "ROSE", "Privado", "PRIVADO", "privado",
    "PRIVATE", "PRIV", "grupo", "10k", "10K", "5K", "5k", "2K", "2k", "3K", "3k", "Cum",
    "CUM", "cum", "pix", "PIX", "pics", "pls", "plz", "please", "subasta", "SUBASTA", "Subasta",
    "LUSH", "Lush", "lush", "MAX", "DADDY", "Papi", "PAPI", "ZADDY", "video", "Video", "VIDEO", "Reais", "REAIS", "reais", "Squit", "squit", "$",
    "Support", "SUPPORT", "support", "sigo", "Silvana", "99", "Squirt", "squirt", "SQUIRT",
]
BLACKLISTED_EMOJIS = [
    "💄", "🌹", "🦄", "🥒", "🎥", "📷", "🎁", "👑", "🔑", "🔥", "😈", "💋", "❤️", "😀", "😃", "😄", "🥵", "😛", "😝", "👄", "👀", "✨", "🐻", "😘", "🤪", "💦", "🐇", "🤭", "🍒", "🫦", "💕", "😉",
]

SCHEMA_V1 = """
CREATE TABLE pulls (
    id TEXT PRIMARY KEY, source TEXT NOT NULL, params_json TEXT NOT NULL,
    started_at REAL NOT NULL, completed_at REAL NOT NULL, status TEXT NOT NULL,
    error TEXT, response_meta_json TEXT, stream_count INTEGER
);
CREATE TABLE observations (
    id INTEGER PRIMARY KEY, pull_id TEXT NOT NULL REFERENCES pulls(id),
    observed_at REAL NOT NULL, source TEXT NOT NULL, room_id TEXT,
    creator_id TEXT, handle TEXT, display_name TEXT, nickname TEXT,
    reported_start REAL, viewers INTEGER, followers INTEGER,
    metrics_json TEXT, stream_json TEXT NOT NULL, room_json TEXT NOT NULL
);
CREATE TRIGGER observations_no_update BEFORE UPDATE ON observations
BEGIN SELECT RAISE(ABORT, 'raw observations are immutable'); END;
CREATE TRIGGER observations_no_delete BEFORE DELETE ON observations
BEGIN SELECT RAISE(ABORT, 'raw observations are immutable'); END;
CREATE TABLE sessions (
    id INTEGER PRIMARY KEY, source TEXT NOT NULL, room_id TEXT NOT NULL,
    reported_start REAL, first_seen REAL NOT NULL, last_seen REAL NOT NULL,
    last_valid_at REAL, peak_viewers INTEGER, status TEXT NOT NULL
);
CREATE INDEX sessions_room ON sessions(source, room_id, last_seen);
CREATE TABLE features (
    observation_id INTEGER PRIMARY KEY, session_id INTEGER NOT NULL, source TEXT NOT NULL,
    observed_at REAL NOT NULL, age REAL, first_seen_age REAL, viewers INTEGER,
    followers INTEGER, peak INTEGER, prev_gap REAL, delta_1m INTEGER, delta_3m INTEGER,
    delta_5m INTEGER, vpm_recent REAL, trend_vpm REAL, accel REAL, lifetime_vpm REAL,
    obs_count INTEGER, quality TEXT
);
CREATE INDEX features_age ON features(source, age, observed_at);
CREATE INDEX features_session ON features(session_id, observed_at);
CREATE TABLE milestones (
    session_id INTEGER NOT NULL, milestone INTEGER NOT NULL,
    below_observation_id INTEGER, above_observation_id INTEGER NOT NULL,
    below_age REAL, above_age REAL, below_at REAL, above_at REAL NOT NULL,
    PRIMARY KEY (session_id, milestone)
);
CREATE TABLE assessments (
    observation_id INTEGER PRIMARY KEY, baseline_version INTEGER NOT NULL, result_json TEXT NOT NULL
);
CREATE TABLE alerts (
    id INTEGER PRIMARY KEY, session_id INTEGER NOT NULL, observation_id INTEGER NOT NULL,
    alert_type TEXT NOT NULL, level INTEGER NOT NULL, reason TEXT NOT NULL,
    created_at REAL NOT NULL, age REAL, viewers INTEGER, metrics_json TEXT,
    support INTEGER, confidence TEXT NOT NULL, startup INTEGER NOT NULL,
    state TEXT NOT NULL, delivered_at REAL, outcome_json TEXT
);
CREATE INDEX alerts_session ON alerts(session_id);
CREATE TABLE alert_state (
    session_id INTEGER NOT NULL, alert_type TEXT NOT NULL, last_level INTEGER NOT NULL,
    last_at REAL NOT NULL, armed INTEGER NOT NULL, PRIMARY KEY (session_id, alert_type)
);
CREATE TABLE outcomes (
    session_id INTEGER PRIMARY KEY, status TEXT NOT NULL, result_json TEXT NOT NULL,
    computed_at REAL NOT NULL
);
CREATE TABLE followups (
    observation_id INTEGER PRIMARY KEY, session_id INTEGER NOT NULL,
    future_peak INTEGER NOT NULL, reached INTEGER NOT NULL, resolved_at REAL NOT NULL
);
"""
SCHEMA_V2 = """
CREATE TABLE IF NOT EXISTS identities (
    creator_key TEXT PRIMARY KEY,
    handle TEXT, nickname TEXT, source TEXT,
    priority INTEGER NOT NULL DEFAULT 0,
    blocked INTEGER NOT NULL DEFAULT 0,
    added_at REAL NOT NULL
);
"""
SCHEMA_V3 = """
ALTER TABLE features ADD COLUMN delta_since_last INTEGER;
"""
SCHEMA_V4 = """
CREATE INDEX IF NOT EXISTS features_window_cover
    ON features(source, age, observed_at, session_id, viewers, followers, trend_vpm, accel);
DROP INDEX IF EXISTS features_age;
"""
SCHEMA_V5 = """
CREATE INDEX IF NOT EXISTS sessions_status ON sessions(source, status, last_seen);
CREATE INDEX IF NOT EXISTS followups_session ON followups(session_id);
"""
SCHEMA_V6 = """
CREATE TABLE IF NOT EXISTS r2_surge_events (
    source TEXT NOT NULL, session_id INTEGER NOT NULL,
    segment_observation_id INTEGER NOT NULL, registered_at REAL NOT NULL,
    PRIMARY KEY (source, session_id)
);
"""
SCHEMA_V7 = """
CREATE TABLE r2_surge_events_session (
    source TEXT NOT NULL, session_id INTEGER NOT NULL,
    segment_observation_id INTEGER NOT NULL, registered_at REAL NOT NULL,
    PRIMARY KEY (source, session_id)
);
INSERT INTO r2_surge_events_session
SELECT event.source, event.session_id, event.segment_observation_id, event.registered_at
FROM r2_surge_events AS event
WHERE event.rowid = (
    SELECT MIN(previous.rowid) FROM r2_surge_events AS previous
    WHERE previous.source = event.source AND previous.session_id = event.session_id
);
DROP TABLE r2_surge_events;
ALTER TABLE r2_surge_events_session RENAME TO r2_surge_events;
"""
SCHEMA_V8 = (
    "DROP INDEX IF EXISTS features_window_cover;"
    "CREATE INDEX features_window_cover ON features(source, age, observed_at, session_id, "
    "viewers, followers, trend_vpm, accel, delta_1m, delta_5m);"
)
MIGRATIONS = (SCHEMA_V1, SCHEMA_V2, SCHEMA_V3, SCHEMA_V4, SCHEMA_V5, SCHEMA_V6, SCHEMA_V7, SCHEMA_V8)


def is_blacklisted_title(title):
    if not title:
        return False
    text = str(title)
    return any(word in text for word in BLACKLISTED_WORDS) or any(
        emoji in text for emoji in BLACKLISTED_EMOJIS
    )


def stream_title(stream, room=None):
    for source in (stream, room or {}):
        for key in ("title", "room_title", "roomTitle", "stream_title", "name", "description", "room_name"):
            value = source.get(key) if isinstance(source, dict) else None
            if value:
                return str(value)
    return ""


def contains_emoji(value):
    return any(
        unicodedata.category(character) in ("So", "Sk") or character == "\u20e3"
        for character in str(value)
    )


MOMENTUM_SQL = (
    "CASE WHEN delta_1m IS NULL OR delta_5m IS NULL OR viewers IS NULL THEN NULL "
    "WHEN delta_1m<10 THEN 0.0 "
    "ELSE MAX(0.0, delta_1m-(delta_5m-delta_1m)/4.0)/MAX(viewers,50) END AS momentum"
)
def momentum_value(features):
    recent, total, viewers = features.get("delta_1m"), features.get("delta_5m"), features.get("viewers")
    if recent is None or total is None or viewers is None:
        return None
    if recent < 10:
        return 0.0
    return max(0.0, recent - (total - recent) / 4) / max(viewers, 50)
def duration_text(start_time, now=None):
    started = epoch_seconds(start_time)
    if started is None:
        return "—"
    seconds = max(0, int((time.time() if now is None else now) - started))
    hours, remainder = divmod(seconds, 3600)
    minutes, seconds = divmod(remainder, 60)
    return f"{hours:02}:{minutes:02}:{seconds:02}"


def time_block(timestamp):
    hour = datetime.fromtimestamp(timestamp).hour
    if hour >= 19 or hour < 2:
        return "peak"
    if hour < 12:
        return "night"
    return "afternoon"


def _time_block_filter_sql(block):
    if block is None:
        return ""
    hour = "CAST(strftime('%H', observed_at, 'unixepoch', 'localtime') AS INTEGER)"
    if block == "peak":
        return f" AND ({hour} >= 19 OR {hour} < 2)"
    if block == "night":
        return f" AND ({hour} >= 2 AND {hour} < 12)"
    if block == "afternoon":
        return f" AND ({hour} >= 12 AND {hour} < 19)"
    raise ValueError(f"Unknown time block: {block}")


def viewer_band(viewers):
    if viewers >= 1000:
        return "top"
    if viewers >= 500:
        return "high"
    if viewers >= HIT_VIEWERS:
        return "hit"
    return "quiet"


def passes_follower_limit(followers, maximum):
    if maximum <= 0 or followers is None:
        return True
    return followers <= maximum


def room_viewers(room):
    try:
        return max(0, int(room.get("user_count") or 0))
    except (AttributeError, TypeError, ValueError):
        return 0


def room_followers(room):
    owner = room.get("owner") or {}
    follow_info = owner.get("follow_info") or {}
    try:
        value = follow_info.get("follower_count")
        return None if value is None else max(0, int(value))
    except (AttributeError, TypeError, ValueError):
        return None


def room_identifier(room, stream=None):
    stream = stream or {}
    return str(room.get("id_str") or room.get("id") or stream.get("rid") or "")


def stream_room(stream, source):
    if source != SOURCE_BUZZCAST:
        return stream.get("data") or {}
    follow_info = {}
    if stream.get("follower_count") is not None:
        follow_info["follower_count"] = stream.get("follower_count")
    return {
        "id_str": str(stream.get("room_id") or ""),
        "user_count": stream.get("viewer_count"),
        "start_time": stream.get("start_time"),
        "share_url": stream.get("share_url"),
        "title": stream_title(stream),
        "_source": SOURCE_BUZZCAST,
        "owner": {
            "display_id": stream.get("username") or "",
            "nickname": stream.get("nickname") or "",
            "follow_info": follow_info,
        },
    }


def make_identity_key(source, handle, nickname, creator_id=None):
    """The ONE way to build a creator key. Used for saving and for matching."""
    return f"{source}:{handle or nickname or creator_id or 'unknown'}"


def identity_from_stream(source, stream, room=None):
    room = room or stream_room(stream, source)
    owner = room.get("owner") or {}
    handle = owner.get("display_id") or None
    nickname = owner.get("nickname") or None
    creator_id = owner.get("id_str") or owner.get("id")
    key = make_identity_key(source, handle, nickname, creator_id)
    return key, handle or nickname or "Unknown", handle, nickname, creator_id


def live_url(handle):
    if not handle:
        raise ValueError("This stream has no creator handle to open.")
    return f"https://www.tiktok.com/@{urllib.parse.quote(handle, safe='')}/live"


def app_data_directory():
    base = os.environ.get("LOCALAPPDATA")
    if base:
        directory = Path(base) / "gotiktoklive" / "desktop"
    else:
        directory = Path.home() / "AppData" / "Local" / "gotiktoklive" / "desktop"
    directory.mkdir(parents=True, exist_ok=True)
    return directory


def sound_path(name):
    for directory in (Path(__file__).resolve().parent, app_data_directory()):
        candidate = directory / name
        if candidate.exists():
            return candidate
    return None


class SoundPlayer:
    """Plays MP3 files through Windows MCI on one dedicated thread."""

    def __init__(self):
        self.queue = queue.Queue()
        self.last_error = None
        if os.name == "nt":
            threading.Thread(target=self._run, daemon=True).start()

    def play(self, name):
        path = sound_path(name)
        if path is None:
            self.last_error = f"Sound file not found: {name}"
        elif os.name == "nt":
            self.queue.put(str(path))

    def _run(self):
        import ctypes

        winmm = ctypes.windll.winmm

        def send(command):
            code = winmm.mciSendStringW(command, None, 0, None)
            if code:
                buffer = ctypes.create_unicode_buffer(256)
                winmm.mciGetErrorStringW(code, buffer, len(buffer))
                self.last_error = f"Sound error: {buffer.value}"
            return code

        while True:
            path = self.queue.get()
            if send(f'open "{path}" type mpegvideo alias alert'):
                continue
            play_error = send("play alert wait")
            close_error = send("close alert")
            if not play_error and not close_error:
                self.last_error = None


SOUNDS = SoundPlayer()


def play_friend_sound():
    SOUNDS.play(FRIEND_SOUND_NAME)


def play_hit_sound():
    SOUNDS.play(HIT_SOUND_NAME)


def play_surge_sound():
    SOUNDS.play(SURGE_SOUND_NAME)
_LAST_EMOJI_SOUND = [float("-inf")]
def play_emoji_sound():
    if time.monotonic() - _LAST_EMOJI_SOUND[0] >= 3:
        _LAST_EMOJI_SOUND[0] = time.monotonic()
        SOUNDS.play(EMOJI_SOUND_NAME)


def visible_chrome_executable():
    if os.name != "nt":
        return None
    import ctypes
    from ctypes import wintypes

    user32 = ctypes.windll.user32
    kernel32 = ctypes.windll.kernel32
    result = {"executable": None}
    callback_type = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    user32.GetClassNameW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
    user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
    user32.GetWindowThreadProcessId.restype = wintypes.DWORD
    kernel32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel32.OpenProcess.restype = wintypes.HANDLE
    kernel32.QueryFullProcessImageNameW.argtypes = [
        wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD),
    ]
    kernel32.QueryFullProcessImageNameW.restype = wintypes.BOOL
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]

    def inspect_window(hwnd, _parameter):
        if not user32.IsWindowVisible(hwnd):
            return True
        class_name = ctypes.create_unicode_buffer(256)
        user32.GetClassNameW(hwnd, class_name, len(class_name))
        if not class_name.value.startswith("Chrome_WidgetWin_"):
            return True
        process_id = wintypes.DWORD()
        user32.GetWindowThreadProcessId(hwnd, ctypes.byref(process_id))
        process = kernel32.OpenProcess(0x1000, False, process_id.value)
        if not process:
            return True
        try:
            executable = ctypes.create_unicode_buffer(32768)
            length = wintypes.DWORD(len(executable))
            if kernel32.QueryFullProcessImageNameW(process, 0, executable, ctypes.byref(length)):
                if Path(executable.value).name.lower() == "chrome.exe":
                    result["executable"] = executable.value
                    return False
        finally:
            kernel32.CloseHandle(process)
        return True

    user32.EnumWindows.argtypes = [callback_type, wintypes.LPARAM]
    user32.EnumWindows.restype = wintypes.BOOL
    user32.EnumWindows(callback_type(inspect_window), 0)
    return result["executable"]


def open_url_in_existing_chrome(url, new_window=False):
    parsed = urllib.parse.urlsplit(url or "")
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        raise ValueError("This stream has no link to open.")
    executable = visible_chrome_executable()
    if not executable:
        raise RuntimeError("Open a Chrome window first; no new window was launched.")
    subprocess.Popen(
        [executable, "--new-window" if new_window else "--new-tab", url],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
    )


def find_go_executable():
    configured = os.environ.get("GOTIKTOKLIVE_GO")
    if configured and Path(configured).is_file():
        return configured
    discovered = shutil.which("go")
    if discovered:
        return discovered
    portable = Path(r"C:\tools\go\bin\go.exe")
    if portable.is_file():
        return str(portable)
    raise RuntimeError("Go was not found. Install Go or set GOTIKTOKLIVE_GO to go.exe.")


def optional_int(value):
    try:
        return None if value is None or value == "" else max(0, int(value))
    except (TypeError, ValueError, OverflowError):
        return None


def epoch_seconds(value):
    try:
        number = float(value)
    except (TypeError, ValueError):
        return None
    if not 0 < number < float("inf"):
        return None
    return number / 1000 if number > 1_000_000_000_000 else number


def numeric_metrics(value, prefix=""):
    found = {}
    if isinstance(value, dict):
        for key, child in value.items():
            found.update(numeric_metrics(child, f"{prefix}.{key}" if prefix else str(key)))
    elif isinstance(value, (int, float)):
        found[prefix] = value
    return found


def median_slope(points):
    slopes = [
        (later[1] - earlier[1]) / (later[0] - earlier[0]) * 60
        for index, earlier in enumerate(points)
        for later in points[index + 1:]
        if later[0] - earlier[0] >= 10
    ]
    return statistics.median(slopes) if slopes else None


def confidence_label(support, widened=False):
    if support < MIN_SUPPORT:
        return "provisional"
    if widened or support < 50:
        return "low"
    return "moderate" if support < 200 else "well-supported"


def odds_value(odds):
    if odds < 10:
        return f"{odds:.1f}"
    return f"{int(round(odds)):,}"


def odds_label(odds):
    return f"1 in {odds_value(odds)}"


def rarity_odds(support, exceeding):
    odds = (support + 1) / (exceeding + 1)
    open_ended = exceeding == 0
    return math.log10(odds), odds_label(odds) + ("+" if open_ended else ""), open_ended


def rarity_score(support, exceeding):
    if support is None or exceeding is None or support < MIN_SUPPORT:
        return None
    return math.log10((support + 1) / (exceeding + 1))


def rarity_text(support, exceeding):
    if support is None or exceeding is None or support < MIN_SUPPORT:
        return None
    return rarity_odds(support, exceeding)[1]


def rarity_value(support, exceeding):
    if support is None or exceeding is None or support < MIN_SUPPORT:
        return None
    return odds_value((support + 1) / (exceeding + 1)) + ("+" if exceeding == 0 else "")


def rarity_band(support, exceeding, growth):
    if support is None or exceeding is None or support < MIN_SUPPORT:
        return RARITY_GREY
    odds = (support + 1) / (exceeding + 1)
    if odds >= 1000:
        return RARITY_VIOLET if growth else RARITY_CYAN
    if odds >= 500:
        return RARITY_CORAL if growth else RARITY_CYAN
    if odds >= 100:
        return RARITY_GOLD
    if odds >= 10:
        return RARITY_BLUE
    return RARITY_GREY


def rarity_tooltip(result, label):
    support = (result or {}).get("support")
    exceeding = (result or {}).get("exceeding")
    if support is None or exceeding is None:
        return ""
    if support < MIN_SUPPORT:
        return f"{label}: insufficient support ({support} sessions)"
    return (
        f"{label}: {rarity_value(support, exceeding)}\n"
        f"{exceeding} of {support} comparable sessions matched or beat this\n"
        f"confidence: {result.get('confidence', 'provisional')}"
    )


def r2_age_bucket(age_minutes):
    return max(0, bisect_right(R2_AGE_BUCKETS, age_minutes) - 1)


def surge_measurement(age_minutes, viewers, readings):
    if age_minutes is None or viewers is None:
        return None, None, None
    for before_age, before_viewers, _observed_at, _observation_id in reversed(readings):
        gap = age_minutes - before_age
        if 0.7 <= gap <= 2 and before_age >= 0.7 and before_viewers > 0:
            now_rate = (viewers - before_viewers) / gap
            before_rate = before_viewers / before_age
            jump = now_rate / before_rate if now_rate >= 100 and now_rate > before_rate else 0.0
            return jump, before_rate, now_rate
    return None, None, None


def r2_rarity_band(score):
    if score is None:
        return RARITY_GREY
    if score >= 1000:
        return RARITY_VIOLET
    if score >= 500:
        return RARITY_CORAL
    if score >= 100:
        return RARITY_GOLD
    if score >= 10:
        return RARITY_BLUE
    return RARITY_GREY


def age_half_width(age):
    if age < 300:
        return 60
    if age < 900:
        return 150
    if age < 3600:
        return 450
    return age * 0.25


def age_bracket(age_seconds):
    if age_seconds is None:
        return None
    if age_seconds < 300:
        return "0-5m"
    if age_seconds < 900:
        return "5-15m"
    if age_seconds < 3600:
        return "15-60m"
    return "60m+"


class IdentityStore:
    """Friends and blocks. Small separate database, so writes are instant."""

    def __init__(self, path, legacy_path=None):
        self.path = str(path)
        is_new = not Path(path).exists()
        with self._connect() as db:
            db.execute(
                "CREATE TABLE IF NOT EXISTS identities (creator_key TEXT PRIMARY KEY, handle TEXT, "
                "nickname TEXT, source TEXT, priority INTEGER NOT NULL DEFAULT 0, "
                "blocked INTEGER NOT NULL DEFAULT 0, added_at REAL NOT NULL, share_url TEXT)"
            )
            db.execute(
                "CREATE TABLE IF NOT EXISTS friend_notes "
                "(creator_key TEXT PRIMARY KEY, note TEXT NOT NULL DEFAULT '')"
            )
        if is_new and legacy_path and Path(legacy_path).exists():
            self._import(legacy_path)

    @contextmanager
    def _connect(self):
        connection = sqlite3.connect(self.path, timeout=2)
        connection.row_factory = sqlite3.Row
        try:
            with connection:
                yield connection
        finally:
            connection.close()

    def _import(self, legacy_path):
        old = sqlite3.connect(str(legacy_path), timeout=15)
        old.row_factory = sqlite3.Row
        try:
            rows = old.execute("SELECT * FROM identities WHERE priority=1 OR blocked=1").fetchall()
        except sqlite3.Error:
            rows = []
        finally:
            old.close()
        for row in rows:
            fallback = row["creator_key"].split(":", 1)[-1]
            self.set_flags(
                row["source"], row["handle"], row["nickname"], fallback,
                friend=True if row["priority"] else None,
                blocked=True if row["blocked"] else None,
            )

    def set_flags(self, source, handle, nickname, creator_id=None, friend=None, blocked=None, share_url=None):
        """None leaves a flag unchanged; True or False sets it."""
        key = make_identity_key(source, handle, nickname, creator_id)
        with self._connect() as db:
            db.execute(
                "INSERT INTO identities VALUES (?,?,?,?,COALESCE(?,0),COALESCE(?,0),?,?) "
                "ON CONFLICT(creator_key) DO UPDATE SET handle=excluded.handle, "
                "nickname=excluded.nickname, priority=COALESCE(?, identities.priority), "
                "blocked=COALESCE(?, identities.blocked), "
                "share_url=COALESCE(excluded.share_url, identities.share_url)",
                (key, handle, nickname, source, friend, blocked, time.time(), share_url, friend, blocked),
            )
        return key

    def update_share_urls(self, urls):
        with self._connect() as db:
            db.executemany(
                "UPDATE identities SET share_url=? WHERE creator_key=?",
                [(url, key) for key, url in urls.items()],
            )

    def delete(self, key):
        with self._connect() as db:
            db.execute("DELETE FROM friend_notes WHERE creator_key=?", (key,))
            db.execute("DELETE FROM identities WHERE creator_key=?", (key,))

    def list_identities(self):
        with self._connect() as db:
            return [
                dict(row) for row in db.execute(
                    "SELECT i.*, COALESCE(n.note, '') AS notes FROM identities i "
                    "LEFT JOIN friend_notes n USING (creator_key) ORDER BY i.added_at DESC"
                )
            ]

    def set_notes(self, creator_key, note):
        with self._connect() as db:
            db.execute(
                "INSERT INTO friend_notes (creator_key, note) VALUES (?,?) "
                "ON CONFLICT(creator_key) DO UPDATE SET note=excluded.note",
                (creator_key, note),
            )

class BaselineRow:
    """One row of the launch-time baseline snapshot. Small and shared by every
    window/distribution, so permanently cached baselines stay cheap."""
    __slots__ = ("session_id", "age", "viewers", "followers", "trend_vpm", "accel", "momentum", "hour")
    FIELDS = __slots__

    def __init__(self, values):
        for name, value in zip(self.FIELDS, values):
            setattr(self, name, value)

    def __getitem__(self, key):
        return getattr(self, self.FIELDS[key] if isinstance(key, int) else key)


def in_time_block(hour, block):
    if block is None or hour is None:
        return True
    if block == "peak":
        return hour >= 19 or hour < 2
    if block == "night":
        return 2 <= hour < 12
    if block == "afternoon":
        return 12 <= hour < 19
    raise ValueError(f"Unknown time block: {block}")


class HistoryStore:
    def __init__(self, path):
        self.path = str(path)
        self.match_time_of_day = False
        self.seen_sources = set()
        self._window_cache = {}
        self._stats_cache = {}
        self.use_window_cache = True
        # Everything the baselines are allowed to see is older than this instant.
        self.baseline_frozen_at = time.time()
        self._baseline_primed = False
        self._baseline_snapshot = {}   # source -> (rows sorted by age, ages)
        self._window_cache_hits = 0
        self._window_cache_misses = 0
        self._outcome_queue = {}  # session_id -> urgent
        self._outcome_done = {}  # session_id -> last computed
        self._r2_reference = None
        self._r2_live = {}
        self._r2_lock = threading.RLock()
        self._r2_refresh_lock = threading.Lock()
        self._r2_logged_segments = set()
        self._r2_log_load_error = None
        self._r2_logged_starts = self._load_r2_logged_starts()
        self._migrate()

    @contextmanager
    def _connect(self):
        connection = sqlite3.connect(self.path, timeout=15)
        connection.row_factory = sqlite3.Row
        try:
            connection.execute("PRAGMA synchronous=NORMAL")
            with connection:
                yield connection
        finally:
            connection.close()

    def _migrate(self):
        connection = sqlite3.connect(self.path, timeout=15)
        try:
            connection.execute("PRAGMA journal_mode=WAL")
            version = connection.execute("PRAGMA user_version").fetchone()[0]
            if version > len(MIGRATIONS):
                raise RuntimeError("The history database was created by a newer version.")
            for index in range(version, len(MIGRATIONS)):
                connection.executescript(f"BEGIN;{MIGRATIONS[index]}PRAGMA user_version={index + 1};COMMIT;")
        finally:
            connection.close()

    def _load_r2_logged_starts(self):
        path = Path(self.path).parent / "r2_log_v2.csv"
        logged = {}
        if not path.exists():
            return logged
        try:
            with path.open("r", newline="", encoding="utf-8") as source:
                for row in csv.DictReader(source):
                    try:
                        room_id = row["room_id"]
                        age = float(row["age"])
                        logged_at = datetime.fromisoformat(row["time"]).timestamp()
                        logged.setdefault(room_id, []).append(logged_at - age * 60)
                    except (KeyError, TypeError, ValueError):
                        continue
        except (OSError, UnicodeError) as error:
            self._r2_log_load_error = str(error)
            return logged
        return logged

    def _insert_pull(self, db, source, started, completed, status, error=None, meta=None, count=None, max_pages=MAX_PAGES):
        pull_id = uuid.uuid4().hex
        db.execute(
            "INSERT INTO pulls VALUES (?,?,?,?,?,?,?,?,?)",
            (pull_id, source, json.dumps({"max_pages": max_pages}), started, completed, status,
             error, None if meta is None else json.dumps(meta, default=str), count),
        )
        return pull_id

    def record_failure(self, source, started, error, max_pages=MAX_PAGES):
        with self._connect() as db:
            self._insert_pull(db, source, started, time.time(), "failed", error=error, max_pages=max_pages)

    def record_success(self, source, data, started, blacklist=False, max_pages=MAX_PAGES):
        completed = time.time()
        streams = data.get("streams") or []
        meta = {key: value for key, value in data.items() if key != "streams"}
        items = []
        with self._connect() as db:
            pull_id = self._insert_pull(db, source, started, completed, "success", meta=meta, count=len(streams), max_pages=max_pages)
            for stream in streams:
                room = stream_room(stream, source)
                title = stream_title(stream, room)
                if source == SOURCE_BUZZCAST and is_blacklisted_title(title):
                    continue
                owner = room.get("owner") or {}
                item = {
                    "source": source,
                    "room_id": room_identifier(room, stream) or None,
                    "reported_start": epoch_seconds(room.get("start_time")),
                    "viewers": optional_int(room.get("user_count")),
                    "followers": room_followers(room),
                    "handle": owner.get("display_id") or None,
                    "display_name": owner.get("display_name") or stream.get("display_name") or None,
                    "nickname": owner.get("nickname") or None,
                    "title": title,
                }
                creator_id = owner.get("id_str") or owner.get("id") or stream.get("user_id")
                item["creator_id"] = None if creator_id is None else str(creator_id)
                cursor = db.execute(
                    "INSERT INTO observations VALUES (NULL,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (pull_id, completed, source, item["room_id"],
                     None if creator_id is None else str(creator_id), item["handle"],
                     owner.get("display_name") or stream.get("display_name"), item["nickname"],
                     item["reported_start"], item["viewers"], item["followers"],
                     json.dumps(numeric_metrics(stream)), json.dumps(stream, default=str),
                     json.dumps(room, default=str)),
                )
                item["observation_id"] = cursor.lastrowid
                items.append(item)
        return self._derive(source, items, completed)

    def _derive(self, source, items, now):
        match_time_of_day = self.match_time_of_day
        display_block = time_block(now) if match_time_of_day else None
        startup = source not in self.seen_sources
        rows, alerts, touched = {}, [], set()
        r2_log_errors = []
        with self._connect() as db:
            for item in items:
                if not item["room_id"] or item["room_id"] in rows:
                    continue
                session = self._session_for(db, source, item, now)
                features = self._features(db, source, session, item, now)
                self._milestones(db, session["id"], features)
                assessment = self._assess(db, features)
                display_assessment = (
                    self._assess(db, features, block=display_block) if display_block is not None else assessment
                )
                db.execute(
                    "INSERT INTO assessments VALUES (?,?,?)",
                    (item["observation_id"], BASELINE_VERSION, json.dumps(assessment)),
                )
                alerts.extend(self._alerts(db, features, assessment, item, startup))
                r2, r2_log_error = self._r2_observe(
                    session, features, item, display_assessment, now, db=db
                )
                new_surge = r2.pop("new_surge", False)
                if r2_log_error:
                    r2_log_errors.append(r2_log_error)
                found = db.execute(
                    "SELECT alert_type, reason FROM alerts WHERE session_id=? ORDER BY id DESC", (session["id"],)
                ).fetchall()
                age = features["age"]
                rows[item["room_id"]] = {
                    "features": features,
                    "assessment": display_assessment,
                    "r2": r2,
                    "new_surge": new_surge,
                    "reason": found[0]["reason"] if found else None,
                    "alert_type": found[0]["alert_type"] if found else None,
                    "early_rocket": age is not None and age <= EARLY_AGE_SECONDS
                    and any(alert["alert_type"] == "Early Rocket" for alert in found),
                }
                touched.add(session["id"])
            ended = set()
            for session in db.execute(
                "SELECT id, last_seen, status FROM sessions WHERE source=? "
                "AND status IN ('observed','unobserved') AND last_seen<?",
                (source, now),
            ).fetchall():
                status = "unknown" if now - session["last_seen"] > SESSION_GAP_SECONDS else "unobserved"
                if status != session["status"]:
                    db.execute("UPDATE sessions SET status=? WHERE id=?", (status, session["id"]))
                if status == "unknown":
                    ended.add(session["id"])
            collected = db.execute(
                "SELECT COUNT(*) FROM sessions WHERE source=? AND reported_start IS NOT NULL", (source,)
            ).fetchone()[0]
        for session_id in touched:
            self._outcome_queue.setdefault(session_id, False)
        for session_id in ended:
            self._outcome_queue[session_id] = True
        self.seen_sources.add(source)
        return {
            "rows": rows, "alerts": alerts, "sessions_collected": collected,
            "r2_log_errors": r2_log_errors,
        }

    def refresh_r2_reference(self, source):
        if not self._r2_refresh_lock.acquire(False):
            return None
        started = time.time()
        try:
            now = self.baseline_frozen_at
            cutoff = now - BASELINE_DAYS * 86400
            bucket_maps = [{} for _ in R2_AGE_BUCKETS]
            latest = {}
            current_session_id = None
            current_segment_id = None
            current_start = None
            current_last_seen = None
            current_maxima = {}
            recent = []

            def finish_segment():
                if current_session_id is None:
                    return
                if current_maxima:
                    for bucket, jump in current_maxima.items():
                        bucket_maps[bucket][current_segment_id] = jump
                latest[current_session_id] = {
                    "segment_id": current_segment_id,
                    "last_seen": current_last_seen,
                    "reported_start": current_start,
                    "readings": tuple(recent),
                    "maxima": dict(current_maxima),
                }

            with self._connect() as db:
                cursor = db.execute(
                    "SELECT f.session_id, f.observation_id, f.observed_at, f.age, f.viewers, "
                    "o.reported_start FROM features f JOIN observations o ON o.id=f.observation_id "
                    "WHERE f.source=? AND f.observed_at>=? AND f.observed_at<? "
                    "ORDER BY f.session_id, f.observed_at, f.observation_id",
                    (source, cutoff, now),
                )
                for row in cursor:
                    session_id = row["session_id"]
                    observed_at = row["observed_at"]
                    reported_start = row["reported_start"]
                    if session_id != current_session_id:
                        finish_segment()
                        current_session_id = session_id
                        current_segment_id = (session_id, row["observation_id"])
                        current_start = reported_start
                        current_last_seen = None
                        current_maxima = {}
                        recent = []
                    start_changed = (
                        reported_start is not None and current_start is not None
                        and abs(reported_start - current_start) > 120
                    )
                    if (current_last_seen is not None
                            and (observed_at - current_last_seen >= SESSION_GAP_SECONDS or start_changed)):
                        finish_segment()
                        current_segment_id = (session_id, row["observation_id"])
                        current_start = reported_start
                        current_maxima = {}
                        recent = []
                    elif reported_start is not None and current_start is None:
                        current_start = reported_start
                    age = None if row["age"] is None else row["age"] / 60
                    viewers = row["viewers"]
                    jump, _before_rate, _now_rate = surge_measurement(age, viewers, recent)
                    if jump is not None:
                        bucket = r2_age_bucket(age)
                        current_maxima[bucket] = max(current_maxima.get(bucket, 0), jump)
                    if age is not None and viewers is not None:
                        recent.append((age, viewers, observed_at, row["observation_id"]))
                        recent = [entry for entry in recent if observed_at - entry[2] <= 180]
                    current_last_seen = observed_at
                finish_segment()

            buckets = []
            for values_by_segment in bucket_maps:
                buckets.append({
                    "values": tuple(sorted(values_by_segment.values())),
                    "by_segment": values_by_segment,
                })
            reference = {
                "buckets": buckets,
                "latest": latest,
                "updated_at": now,
            }
            with self._r2_lock:
                for session_id, state in self._r2_live.items():
                    seed = latest.get(session_id)
                    same_start = (
                        seed is not None and (
                            state["reported_start"] is None or seed["reported_start"] is None
                            or abs(state["reported_start"] - seed["reported_start"]) <= 120
                        )
                    )
                    if (seed is None or not same_start or now - state["last_seen"] >= SESSION_GAP_SECONDS
                            or now - seed["last_seen"] >= SESSION_GAP_SECONDS):
                        continue
                    old_segment_id = state["segment_id"]
                    if old_segment_id in self._r2_logged_segments:
                        self._r2_logged_segments.add(seed["segment_id"])
                    if seed["segment_id"] in self._r2_logged_segments:
                        state["logged"] = True
                    state["segment_id"] = seed["segment_id"]
                    maxima = dict(state["maxima"])
                    for bucket, jump in seed["maxima"].items():
                        maxima[bucket] = max(maxima.get(bucket, 0), jump)
                    state["maxima"] = maxima
                    readings = {reading[3]: reading for reading in seed["readings"]}
                    readings.update({reading[3]: reading for reading in state["readings"]})
                    state["readings"] = sorted(readings.values(), key=lambda reading: reading[2])
                self._r2_reference = reference
            return {"elapsed": time.time() - started, "streams": len(latest)}
        finally:
            self._r2_refresh_lock.release()

    def _r2_score(self, reference, bucket, jump, segment_id):
        if reference is None or jump is None or jump <= 0:
            return None
        table = reference["buckets"][bucket]
        values = table["values"]
        own_jump = table["by_segment"].get(segment_id)
        support = len(values) - (own_jump is not None)
        if support < MIN_SUPPORT:
            return None
        exceeding = len(values) - bisect_left(values, jump)
        if own_jump is not None and own_jump >= jump:
            exceeding -= 1
        return support / max(exceeding, 1)

    def _r2_result(self, reference, state):
        current = self._r2_score(
            reference, state.get("current_bucket"), state.get("current_jump"), state["segment_id"]
        )
        best = state.get("best_score", 0)
        for bucket, jump in state["maxima"].items():
            score = self._r2_score(reference, bucket, jump, state["segment_id"])
            if score is not None:
                best = max(best, score)
        state["best_score"] = best
        now = time.time()
        held, held_at = state.get("held", (None, 0))
        if now - held_at > SURGE_HOLD_SECONDS:
            held = None
        if current is not None and (held is None or current >= held):
            held = current
            state["held"] = (current, now)
        return {
            "jump": state.get("current_jump", 0),
            "before": state.get("before_rate"),
            "now": state.get("now_rate"),
            "current": held,
            "live": current,
            "best": best or None,
        }

    def _append_r2_log(self, now, item, features, before_rate, now_rate, jump, score, assessment):
        best_r1 = None
        for name in ("level", "velocity", "acceleration", "milestone"):
            result = assessment.get(name)
            if result and result.get("support") is not None:
                candidate = rarity_score(result["support"], result.get("exceeding"))
                if candidate is not None and (best_r1 is None or candidate > best_r1[0]):
                    best_r1 = (candidate, result)
        r1 = "—" if best_r1 is None else rarity_text(best_r1[1]["support"], best_r1[1]["exceeding"])
        name = item.get("handle") or item.get("nickname") or item.get("display_name") or "Unknown"
        path = Path(self.path).parent / "r2_log_v2.csv"
        with _R2_LOG_LOCK:
            write_header = not path.exists() or path.stat().st_size == 0
            with path.open("a", newline="", encoding="utf-8") as output:
                writer = csv.writer(output)
                if write_header:
                    writer.writerow(("time", "room_id", "name", "age", "viewers", "before", "now", "jump", "R2", "R1"))
                writer.writerow((
                    datetime.fromtimestamp(now).isoformat(timespec="seconds"),
                    item["room_id"], name, features["age"] / 60, features["viewers"],
                    before_rate, now_rate, jump, score, r1,
                ))

    def _r2_observe(self, session, features, item, assessment, now, db=None):
        session_id = session["id"]
        reported_start = item["reported_start"]
        current_age = None if features["age"] is None else features["age"] / 60
        viewers = features["viewers"]
        with self._r2_lock:
            reference = self._r2_reference
            state = self._r2_live.get(session_id)
            reset = state is not None and (
                now - state["last_seen"] >= SESSION_GAP_SECONDS
                or (
                    reported_start is not None and state["reported_start"] is not None
                    and abs(reported_start - state["reported_start"]) > 120
                )
            )
            if reset:
                state = None
            if state is None:
                seed = None if reference is None else reference["latest"].get(session_id)
                if (seed is not None and now - seed["last_seen"] < SESSION_GAP_SECONDS
                        and not (reported_start is not None and seed["reported_start"] is not None
                                 and abs(reported_start - seed["reported_start"]) > 120)):
                    state = {
                        "segment_id": seed["segment_id"],
                        "reported_start": seed["reported_start"],
                        "last_seen": seed["last_seen"],
                        "readings": list(seed["readings"]),
                        "maxima": dict(seed["maxima"]),
                        "best_score": 0,
                        "logged": seed["segment_id"] in self._r2_logged_segments,
                    }
                else:
                    state = {
                        "segment_id": (session_id, item["observation_id"]),
                        "reported_start": reported_start,
                        "last_seen": now,
                        "readings": [],
                        "maxima": {},
                        "best_score": 0,
                        "logged": False,
                    }
                self._r2_live[session_id] = state
            observation_id = item["observation_id"]
            state["readings"] = [reading for reading in state["readings"] if reading[3] != observation_id]
            jump, before_rate, now_rate = surge_measurement(current_age, viewers, state["readings"])
            bucket = r2_age_bucket(current_age) if jump is not None else None
            if jump is not None:
                state["maxima"][bucket] = max(state["maxima"].get(bucket, 0), jump)
            if current_age is not None and viewers is not None:
                state["readings"].append((current_age, viewers, now, observation_id))
                state["readings"] = [reading for reading in state["readings"] if now - reading[2] <= 180]
            if state["reported_start"] is None and reported_start is not None:
                state["reported_start"] = reported_start
            state["last_seen"] = now
            state["current_bucket"] = bucket
            state["current_jump"] = jump if jump is not None else 0
            state["before_rate"] = before_rate
            state["now_rate"] = now_rate
            result = self._r2_result(reference, state)
            result["new_surge"] = bool(
                db is not None and result["live"] is not None and result["live"] >= SURGE_MIN_ODDS and result["jump"] > 0
                and self._record_surge_event(
                    db, item["source"], session_id, state["segment_id"], now
                )
            )
            should_log = (
                result["live"] is not None and result["live"] >= 1000
                and jump is not None and not state.get("logged")
            )
            if should_log:
                logged_start = now - features["age"]
                if any(
                    abs(logged_start - old_start) <= 120
                    for old_start in self._r2_logged_starts.get(item["room_id"], ())
                ):
                    state["logged"] = True
                    self._r2_logged_segments.add(state["segment_id"])
                    return result, None
                try:
                    self._append_r2_log(now, item, features, before_rate, now_rate, jump, result["live"], assessment)
                except (OSError, UnicodeError) as error:
                    return result, str(error)
                self._r2_logged_segments.add(state["segment_id"])
                state["logged"] = True
                self._r2_logged_starts.setdefault(item["room_id"], []).append(logged_start)
            return result, None

    @staticmethod
    def _record_surge_event(db, source, session_id, segment_id, now):
        cursor = db.execute(
            "INSERT OR IGNORE INTO r2_surge_events "
            "(source, session_id, segment_observation_id, registered_at) VALUES (?,?,?,?)",
            (source, session_id, segment_id[1], now),
        )
        return cursor.rowcount == 1

    def refresh_live_r2_scores(self, rows):
        with self._r2_lock:
            reference = self._r2_reference
            for row in rows.values():
                state = self._r2_live.get(row["features"]["session_id"])
                if state is not None:
                    row["r2"] = self._r2_result(reference, state)

    def update_outcomes(self):
        """Called after results are already on screen."""
        now = time.time()
        due = [
            session_id for session_id, urgent in self._outcome_queue.items()
            if urgent or now - self._outcome_done.get(session_id, 0) >= OUTCOME_INTERVAL_SECONDS
        ]
        due.sort(key=lambda session_id: self._outcome_done.get(session_id, 0))
        if not due:
            return
        with self._connect() as db:
            for session_id in due[:OUTCOME_BATCH]:
                self._outcomes(db, session_id, now)
        for session_id in due[:OUTCOME_BATCH]:
            self._outcome_queue.pop(session_id, None)
            self._outcome_done[session_id] = now

    def _session_for(self, db, source, item, now):
        start = item["reported_start"]
        session = db.execute(
            "SELECT * FROM sessions WHERE source=? AND room_id=? ORDER BY last_seen DESC LIMIT 1",
            (source, item["room_id"]),
        ).fetchone()
        if session is not None:
            known = start is not None and session["reported_start"] is not None
            same_start = known and abs(start - session["reported_start"]) <= 120
            limit = SAME_START_GAP_SECONDS if same_start else SESSION_GAP_SECONDS
            if (known and not same_start) or now - session["last_seen"] > limit:
                session = None
        viewers = item["viewers"]
        valid_at = None if viewers is None else now
        if session is None:
            session_id = db.execute(
                "INSERT INTO sessions VALUES (NULL,?,?,?,?,?,?,?,'observed')",
                (source, item["room_id"], start, now, now, valid_at, viewers),
            ).lastrowid
        else:
            session_id = session["id"]
            peaks = [value for value in (session["peak_viewers"], viewers) if value is not None]
            db.execute(
                "UPDATE sessions SET reported_start=COALESCE(reported_start,?), last_seen=?, "
                "last_valid_at=COALESCE(?,last_valid_at), peak_viewers=?, status='observed' WHERE id=?",
                (start, now, valid_at, max(peaks) if peaks else None, session_id),
            )
        return db.execute("SELECT * FROM sessions WHERE id=?", (session_id,)).fetchone()

    def _features(self, db, source, session, item, now):
        viewers = item["viewers"]
        start = session["reported_start"]
        age = now - start if start is not None and now >= start else None
        history = db.execute(
            "SELECT observed_at, viewers FROM features WHERE session_id=? AND viewers IS NOT NULL "
            "AND observed_at>=? ORDER BY observed_at",
            (session["id"], now - 900),
        ).fetchall()
        count = db.execute(
            "SELECT COUNT(*) FROM features WHERE session_id=? AND viewers IS NOT NULL", (session["id"],)
        ).fetchone()[0] + (viewers is not None)
        feature = {
            "observation_id": item["observation_id"], "session_id": session["id"], "source": source,
            "observed_at": now, "age": age, "first_seen_age": now - session["first_seen"],
            "viewers": viewers, "followers": item["followers"], "peak": session["peak_viewers"],
            "prev_gap": None, "delta_1m": None, "delta_3m": None, "delta_5m": None,
            "vpm_recent": None, "trend_vpm": None, "accel": None, "lifetime_vpm": None,
            "obs_count": count, "quality": "missing-viewers", "delta_since_last": None,
        }
        if viewers is not None:
            if history:
                previous = history[-1]
                gap = now - previous["observed_at"]
                feature["prev_gap"] = gap
                feature["delta_since_last"] = viewers - previous["viewers"]
                # Fast refreshes give tiny gaps: compare with a sample 10s+ old.
                for row in reversed(history):
                    span = now - row["observed_at"]
                    if span >= 10:
                        if span <= COVERAGE_GAP_SECONDS:
                            feature["vpm_recent"] = (viewers - row["viewers"]) / span * 60
                        break
            for name, window in (("delta_1m", 60), ("delta_3m", 180), ("delta_5m", 300)):
                near = [row for row in history if 0.5 * window <= now - row["observed_at"] <= 1.75 * window]
                if near:
                    reference = min(near, key=lambda row: abs(now - row["observed_at"] - window))
                    feature[name] = viewers - reference["viewers"]
            points = [(row["observed_at"], row["viewers"]) for row in history if now - row["observed_at"] <= 600]
            # median_slope is quadratic, so thin dense histories.
            if len(points) > 40:
                step = math.ceil(len(points) / 40)
                points = points[::step]
            points.append((now, viewers))
            if len(points) >= 3:
                feature["trend_vpm"] = median_slope(points)
            if len(points) >= 5 and points[-1][0] - points[0][0] >= 120:
                middle = len(points) // 2
                first = median_slope(points[:middle + 1])
                second = median_slope(points[middle:])
                half_minutes = (points[-1][0] - points[0][0]) / 120
                if first is not None and second is not None:
                    feature["accel"] = (second - first) / half_minutes
            if age is not None and age >= 30:
                feature["lifetime_vpm"] = viewers / (age / 60)
            feature["quality"] = "no-start-time" if age is None else "sparse" if count < 3 else "good"
        columns = ",".join(feature)
        marks = ",".join("?" for _ in feature)
        db.execute(f"INSERT INTO features ({columns}) VALUES ({marks})", tuple(feature.values()))
        return feature

    def _milestones(self, db, session_id, feature):
        viewers = feature["viewers"]
        if viewers is None or viewers < MILESTONES[0]:
            return
        have = {
            row[0] for row in db.execute("SELECT milestone FROM milestones WHERE session_id=?", (session_id,))
        }
        for milestone in MILESTONES:
            if viewers < milestone:
                break
            if milestone in have:
                continue
            below = db.execute(
                "SELECT observation_id, age, observed_at FROM features WHERE session_id=? AND viewers<? "
                "AND observed_at<? ORDER BY observed_at DESC LIMIT 1",
                (session_id, milestone, feature["observed_at"]),
            ).fetchone()
            db.execute(
                "INSERT OR IGNORE INTO milestones VALUES (?,?,?,?,?,?,?,?)",
                (session_id, milestone, below["observation_id"] if below else None,
                 feature["observation_id"], below["age"] if below else None, feature["age"],
                 below["observed_at"] if below else None, feature["observed_at"]),
            )

    def load_baseline_snapshot(self, db, source):
        """Read the whole 30-day baseline ONCE, from the launch-time cut-off.
        This is the only query that ever supplies baseline data. Rows written
        after launch have observed_at >= baseline_frozen_at and are excluded."""
        if source in self._baseline_snapshot:
            return self._baseline_snapshot[source]
        frozen = self.baseline_frozen_at
        hour = "CAST(strftime('%H', observed_at, 'unixepoch', 'localtime') AS INTEGER)"
        cursor = db.execute(
            "SELECT session_id, age, viewers, followers, trend_vpm, accel, "
            + MOMENTUM_SQL + ", " + hour + " FROM features "
            "WHERE source=? AND age IS NOT NULL AND observed_at<? AND observed_at>=? "
            "ORDER BY age",
            (source, frozen, frozen - BASELINE_DAYS * 86400),
        )
        rows = [BaselineRow(row) for row in cursor]
        snapshot = (rows, [row.age for row in rows])
        self._baseline_snapshot[source] = snapshot
        return snapshot

    def _window_rows(self, db, source, age, now, factor, block=None):
        """Return one frozen baseline window. `now` is ignored on purpose:
        windows are sliced from the launch-time snapshot, so a window built
        later in the run is identical to one built at launch."""
        bucket = int(age // 30)
        key = (source, bucket, factor, block)
        if self.use_window_cache:
            cached = self._window_cache.get(key)
            if cached is not None:
                self._window_cache_hits += 1
                return cached[0], cached[1], cached[2]
        self._window_cache_misses += 1
        center = bucket * 30 + 15
        half = age_half_width(center) * factor
        low, high = max(0, center - half), center + half
        snapshot_rows, ages = self.load_baseline_snapshot(db, source)
        rows = snapshot_rows[bisect_left(ages, low):bisect_right(ages, high)]
        if block is not None:
            rows = [row for row in rows if in_time_block(row.hour, block)]
        frozen = self.baseline_frozen_at
        if self.use_window_cache:
            self._window_cache[key] = (rows, low, high, frozen)
        return rows, low, high

    def _window_stats(self, rows, key, age, signal, follower_bucket):
        """One value per session, sorted once, so lookups are a binary search."""
        cached = self._stats_cache.get(key)
        if cached is not None and cached[0] is rows:
            return cached[1:]
        center = int(age // 30) * 30 + 15
        followers = None if follower_bucket is None else 2 ** (follower_bucket / 2) - 1
        # Only the chosen VALUE is cached (not a (distance, value) tuple per
        # session); distances are scratch data for the dedupe pass. Frozen
        # baselines live for the whole run, so this keeps them compact.
        chosen, distances = {}, {}
        for row in rows:
            value = row[signal]
            if value is None:
                continue
            if followers is not None and (
                row["followers"] is None or not followers * 0.5 <= row["followers"] <= followers * 2 + 100
            ):
                continue
            distance = abs(row["age"] - center)
            session_id = row["session_id"]
            best = distances.get(session_id)
            if best is None or distance < best:
                distances[session_id] = distance
                chosen[session_id] = value
        values = sorted(chosen.values())
        middle = statistics.median(values) if values else None
        mad = statistics.median(abs(item - middle) for item in values) if values else None
        self._stats_cache[key] = (rows, chosen, values, mad)
        return chosen, values, mad

    BASELINE_SIGNALS = ("viewers", "trend_vpm", "accel", "momentum")
    BASELINE_BLOCKS = ("peak", "night", "afternoon")

    def prime_baselines(self, source):
        """Build every baseline distribution once, at launch, then freeze it.

        Runs on the history worker before the first pull is scored. Everything
        here reads the same launch-time snapshot (baseline_frozen_at), so data
        written during this run cannot shift a threshold. A key that is not
        primed (an unusually old stream, a widened factor, a follower bucket)
        is computed at most once later from that same frozen snapshot and then
        cached forever - it is never recomputed.
        """
        if self._baseline_primed:
            return {"elapsed": 0.0, "windows": 0, "distributions": 0, "already": True}
        started = time.time()
        frozen = self.baseline_frozen_at
        blocks = (None,) + (self.BASELINE_BLOCKS if self.match_time_of_day else ())
        windows = distributions = 0
        with self._connect() as db:
            snapshot_rows, _ages = self.load_baseline_snapshot(db, source)
            max_age = min(
                snapshot_rows[-1].age if snapshot_rows else 0,
                BASELINE_PRIME_MAX_AGE_SECONDS,
            )
            for block in blocks:
                for bucket in range(int(max_age // 30) + 1):
                    age = bucket * 30 + 15
                    # factor=1 is what _compare uses whenever support >= MIN_SUPPORT;
                    # wider factors are lazily built from the same frozen snapshot.
                    rows, _low, _high = self._window_rows(db, source, age, frozen, 1, block=block)
                    windows += 1
                    for signal in self.BASELINE_SIGNALS:
                        key = (source, bucket, 1, signal, None, block)
                        self._window_stats(rows, key, age, signal, None)
                        distributions += 1
        self._baseline_primed = True
        return {
            "elapsed": time.time() - started, "windows": windows,
            "distributions": distributions, "already": False,
        }

    def _compare(self, db, feature, signal, followers=None, block=None):
        value, age = feature[signal], feature["age"]
        if value is None or age is None:
            return None
        follower_bucket = None if followers is None else round(math.log2(followers + 1) * 2)
        for factor in (1, 2, 4):
            rows, low, high = self._window_rows(
                db, feature["source"], age, feature["observed_at"], factor, block=block
            )
            key = (feature["source"], int(age // 30), factor, signal, follower_bucket, block)
            chosen, values, mad = self._window_stats(rows, key, age, signal, follower_bucket)
            own = chosen.get(feature["session_id"])
            support = len(values) - (own is not None)
            if support >= MIN_SUPPORT:
                break
        # Remove this session's own value from the comparison.
        skip = None if own is None else bisect_left(values, own)
        below = bisect_left(values, value)
        equal = bisect_right(values, value) - below
        exceeding = len(values) - below
        if own is not None:
            below -= own < value
            equal -= own == value
            exceeding -= own >= value

        def at(index):
            return values[index + (skip is not None and index >= skip)]

        result = {
            "version": BASELINE_VERSION, "window": [low, high], "support": support,
            "confidence": confidence_label(support, factor > 1),
            "percentile": None, "median": None, "mad": None, "exceeding": exceeding,
        }
        if support >= MIN_SUPPORT:
            result["percentile"] = 100 * (below + 0.5 * equal) / support
            result["median"] = (at((support - 1) // 2) + at(support // 2)) / 2
            result["mad"] = mad
        return result

    def _milestone_rarity(self, db, feature, block=None):
        row = db.execute(
            "SELECT milestone, above_age FROM milestones WHERE session_id=? AND above_observation_id=? "
            "ORDER BY milestone DESC LIMIT 1",
            (feature["session_id"], feature["observation_id"]),
        ).fetchone()
        if row is None or row["above_age"] is None:
            return None
        age, now = row["above_age"], self.baseline_frozen_at
        eligible = (
            "SELECT session_id FROM features WHERE source=? AND age<=? AND observed_at<? "
            "AND observed_at>=? AND session_id!=? AND viewers IS NOT NULL"
        ) + _time_block_filter_sql(block)
        values = (feature["source"], age, now, now - BASELINE_DAYS * 86400, feature["session_id"])
        support = db.execute(f"SELECT COUNT(DISTINCT session_id) FROM ({eligible})", values).fetchone()[0]
        exceeding, percentile = 0, None
        if support >= MIN_SUPPORT:
            exceeding = db.execute(
                f"SELECT COUNT(*) FROM milestones WHERE milestone=? AND above_age<=? AND above_at<? "
                f"AND session_id IN ({eligible})",
                (row["milestone"], age, now) + values,
            ).fetchone()[0]
            percentile = 100 * (1 - exceeding / support)
        return {
            "version": BASELINE_VERSION, "window": [0, age], "support": support,
            "confidence": confidence_label(support), "percentile": percentile,
            "exceeding": exceeding, "milestone": row["milestone"],
        }

    def _assess(self, db, feature, block=None):
        """Score an observation against baselines frozen at launch.
        The window and stats caches are never expired or cleared here."""
        context = None
        if feature["followers"] is not None:
            context = self._compare(db, feature, "viewers", followers=feature["followers"], block=block)
        return {
            "level": self._compare(db, feature, "viewers", block=block),
            "velocity": self._compare(db, feature, "trend_vpm", block=block),
            "acceleration": self._compare(db, feature, "accel", block=block),
            "momentum": self._compare(
                db, dict(feature, momentum=momentum_value(feature)), "momentum", block=block
            ) if momentum_value(feature) else None,
            "milestone": self._milestone_rarity(db, feature, block=block),
            "follower_context": context,
        }

    def _alerts(self, db, feature, assessment, item, startup):
        viewers, age, trend = feature["viewers"], feature["age"], feature["trend_vpm"]
        if viewers is None:
            return []
        session_id, now = feature["session_id"], feature["observed_at"]
        if viewers < HIT_VIEWERS * 0.7:
            db.execute("UPDATE alert_state SET armed=1 WHERE session_id=? AND alert_type='Hot Now'", (session_id,))
        if trend is not None and trend < RISING_MIN_VPM / 2:
            db.execute("UPDATE alert_state SET armed=1 WHERE session_id=? AND alert_type='Rising Fast'", (session_id,))
        candidates = []
        if viewers >= HIT_VIEWERS:
            candidates.append(("Hot Now", f"{viewers:,} viewers (fixed threshold)", "provisional", None))
        if age is not None and age <= EARLY_AGE_SECONDS and viewers >= ROCKET_MIN_VIEWERS:
            signals = [("audience", assessment["level"]), ("milestone timing", assessment["milestone"])]
            supported = [(name, result) for name, result in signals if result and result["percentile"] is not None]
            unusual = [(name, result) for name, result in supported if result["percentile"] >= 97]
            if unusual:
                name, result = max(unusual, key=lambda entry: entry[1]["percentile"])
                odds = rarity_odds(result["support"], result["exceeding"])[1]
                candidates.append((
                    "Early Rocket", f"{name} {odds} at {age / 60:.1f} min",
                    result["confidence"], result["support"],
                ))
            elif not supported and age <= PROVISIONAL_ROCKET_AGE and viewers >= PROVISIONAL_ROCKET_VIEWERS:
                candidates.append((
                    "Early Rocket", f"{viewers:,} viewers at {age / 60:.1f} min (fixed threshold)",
                    "provisional", None,
                ))
        gain = feature["delta_3m"] if feature["delta_3m"] is not None else feature["delta_5m"]
        if (trend is not None and trend >= RISING_MIN_VPM and gain is not None and gain >= RISING_MIN_GAIN
                and (feature["vpm_recent"] or 0) > 0):
            velocity = assessment["velocity"]
            reason = f"+{gain:,} viewers, trend {trend:,.0f}/min"
            if not velocity or velocity["percentile"] is None:
                candidates.append(("Rising Fast", reason + " (fixed threshold)", "provisional", None))
            elif velocity["percentile"] >= 90:
                odds = rarity_odds(velocity["support"], velocity["exceeding"])[1]
                candidates.append((
                    "Rising Fast", f"{reason}, {odds} for age",
                    velocity["confidence"], velocity["support"],
                ))
        context = assessment["follower_context"]
        if viewers >= HIT_VIEWERS and context and context["percentile"] is not None and context["percentile"] >= 97:
            odds = rarity_odds(context["support"], context["exceeding"])[1]
            candidates.append((
                "Breakout", f"{odds} for age among similar follower counts",
                context["confidence"], context["support"],
            ))
        level = max([mark for mark in MILESTONES if viewers >= mark], default=0)
        created = []
        for alert_type, reason, confidence, support in candidates:
            state = db.execute(
                "SELECT * FROM alert_state WHERE session_id=? AND alert_type=?", (session_id, alert_type)
            ).fetchone()
            if state is not None and level <= state["last_level"]:
                if not state["armed"] or now - state["last_at"] < ALERT_COOLDOWN_SECONDS:
                    continue
            db.execute(
                "INSERT OR REPLACE INTO alert_state VALUES (?,?,?,?,0)", (session_id, alert_type, level, now)
            )
            alert_id = db.execute(
                "INSERT INTO alerts VALUES (NULL,?,?,?,?,?,?,?,?,?,?,?,?,'new',NULL,NULL)",
                (session_id, feature["observation_id"], alert_type, level, reason, now, age, viewers,
                 json.dumps({"features": feature, "assessment": assessment}), support, confidence, int(startup)),
            ).lastrowid
            created.append({
                "id": alert_id, "type": alert_type, "reason": reason, "confidence": confidence,
                "startup": startup, "followers": item["followers"], "viewers": viewers,
                "creator": item["handle"] or item["nickname"] or "LIVE",
                "handle": item["handle"], "nickname": item["nickname"], "title": item["title"],
            })
        return created

    def _outcomes(self, db, session_id, now):
        session = db.execute("SELECT * FROM sessions WHERE id=?", (session_id,)).fetchone()
        rows = db.execute(
            "SELECT observation_id, observed_at, age, viewers FROM features "
            "WHERE session_id=? AND viewers IS NOT NULL ORDER BY observed_at",
            (session_id,),
        ).fetchall()
        if not rows:
            return
        times = [row["observed_at"] for row in rows]
        covered = times[:]
        for index in range(len(rows) - 2, -1, -1):
            if times[index + 1] - times[index] <= COVERAGE_GAP_SECONDS:
                covered[index] = covered[index + 1]

        def window_peak(index, seconds):
            end = bisect_right(times, times[index] + seconds)
            return max((row["viewers"] for row in rows[index + 1:end]), default=rows[index]["viewers"])

        peak_index = max(range(len(rows)), key=lambda index: rows[index]["viewers"])
        peak = rows[peak_index]["viewers"]
        followed = covered[0] - times[0] >= FOLLOWUP_SECONDS
        status = "complete" if followed else "unknown" if session["status"] == "unknown" else "pending"
        early = None
        if any(row["age"] is not None and row["age"] <= 1800 and row["viewers"] >= 500 for row in rows):
            early = True
        elif rows[0]["age"] is not None and rows[0]["age"] <= EARLY_AGE_SECONDS:
            if rows[0]["age"] + covered[0] - times[0] >= 1800:
                early = False
        cooled = next((row for row in rows[peak_index + 1:] if row["viewers"] <= peak / 2), None)
        result = {
            "peak": peak,
            "viewer_gain": peak - rows[0]["viewers"],
            "seconds_to_peak": times[peak_index] - times[0],
            "reached_500_in_first_30m": early,
            "seconds_to_half_after_peak": cooled["observed_at"] - times[peak_index] if cooled else None,
            "last_to_peak_ratio": rows[-1]["viewers"] / peak if peak else None,
        }
        db.execute(
            "INSERT OR REPLACE INTO outcomes VALUES (?,?,?,?)", (session_id, status, json.dumps(result), now)
        )
        resolved = {
            row[0] for row in db.execute("SELECT observation_id FROM followups WHERE session_id=?", (session_id,))
        }
        for index, row in enumerate(rows):
            if row["observation_id"] in resolved or covered[index] - times[index] < FOLLOWUP_SECONDS:
                continue
            future = window_peak(index, FOLLOWUP_SECONDS)
            reached = future >= max(row["viewers"] * 2, row["viewers"] + 100)
            db.execute(
                "INSERT INTO followups VALUES (?,?,?,?,?)",
                (row["observation_id"], session_id, future, int(reached), now),
            )
        positions = {row["observation_id"]: index for index, row in enumerate(rows)}
        for alert in db.execute("SELECT id, observation_id FROM alerts WHERE session_id=?", (session_id,)).fetchall():
            index = positions.get(alert["observation_id"])
            if index is None:
                continue
            best = max(rows[index:], key=lambda row: row["viewers"])
            outcome = {
                "observed_future_peak": best["viewers"],
                "future_gain": best["viewers"] - rows[index]["viewers"],
                "seconds_to_peak": best["observed_at"] - times[index],
                "horizon_peaks": {
                    str(seconds): window_peak(index, seconds) if covered[index] - times[index] >= seconds else None
                    for seconds in (300, 900, FOLLOWUP_SECONDS)
                },
                "future_milestones": [
                    mark for mark in MILESTONES if rows[index]["viewers"] < mark <= best["viewers"]
                ],
            }
            db.execute("UPDATE alerts SET outcome_json=? WHERE id=?", (json.dumps(outcome), alert["id"]))

    def alert_history(self, limit=200):
        with self._connect() as db:
            return [dict(row) for row in db.execute(
                "SELECT a.*, o.handle, o.nickname, o.source, o.room_json FROM alerts a "
                "JOIN observations o ON o.id=a.observation_id ORDER BY a.id DESC LIMIT ?",
                (limit,),
            )]

    def leaderboard_stats(self, source=None, bracket="Absolute"):
        where, params = ("AND f.source=?", (source,)) if source else ("", ())
        with self._connect() as db:
            feature_rows = db.execute(
                "SELECT f.session_id, f.observed_at, f.age, f.viewers, f.vpm_recent, f.trend_vpm, "
                "f.accel, f.lifetime_vpm, f.quality, o.handle, o.nickname, o.display_name "
                "FROM features f JOIN observations o ON o.id=f.observation_id "
                f"WHERE f.viewers IS NOT NULL {where} ORDER BY f.session_id, f.observed_at",
                params,
            ).fetchall()
            milestone_rows = db.execute("SELECT session_id, milestone FROM milestones ORDER BY milestone").fetchall()
            outcome_rows = db.execute("SELECT session_id, status, result_json FROM outcomes").fetchall()
            session_rows = db.execute("SELECT * FROM sessions").fetchall()
        milestones = {}
        for row in milestone_rows:
            milestones.setdefault(row["session_id"], []).append(row["milestone"])
        outcomes = {}
        for row in outcome_rows:
            try:
                outcomes[row["session_id"]] = (row["status"], json.loads(row["result_json"] or "{}"))
            except (ValueError, TypeError):
                outcomes[row["session_id"]] = (row["status"], {})
        sessions = {row["id"]: dict(row) for row in session_rows}
        grouped = {}
        for row in feature_rows:
            grouped.setdefault(row["session_id"], []).append(row)
        stats = []
        for session_id, obs in grouped.items():
            session = sessions.get(session_id, {})
            handle = next((r["handle"] for r in obs if r["handle"]), None)
            nickname = next((r["nickname"] for r in obs if r["nickname"]), None)
            peak_obs = max(obs, key=lambda r: r["viewers"])
            times = [r["observed_at"] for r in obs]
            age_at_peak = peak_obs["age"]
            if age_at_peak is None:
                age_at_peak = peak_obs["observed_at"] - session.get("first_seen", peak_obs["observed_at"])
            bracket_name = age_bracket(age_at_peak)
            one_shot = len(obs) == 1
            if bracket == "1-shot":
                if not one_shot:
                    continue
            elif bracket != "Absolute" and bracket_name != bracket:
                continue
            status, outcome = outcomes.get(session_id, ("unknown", {}))
            marks = milestones.get(session_id, [])
            stats.append({
                "session_id": session_id,
                "identity": handle or nickname or obs[0]["display_name"] or "Unknown",
                "handle": handle,
                "nickname": nickname,
                "source": session.get("source"),
                "bracket": "1-shot" if one_shot else (bracket_name or "unknown"),
                "age_at_peak": age_at_peak,
                "duration": times[-1] - times[0],
                "peak": peak_obs["viewers"],
                "max_interval": max((b - a for a, b in zip(times, times[1:])), default=0.0),
                "peak_vpm": peak_obs["vpm_recent"],
                "trend_vpm": peak_obs["trend_vpm"],
                "accel": max((r["accel"] for r in obs if r["accel"] is not None), default=None),
                "lifetime_vpm": peak_obs["lifetime_vpm"],
                "milestones": marks,
                "milestone_count": len(marks),
                "obs_count": len(obs),
                "quality": obs[0]["quality"],
                "status": status,
                "seconds_to_peak": outcome.get("seconds_to_peak"),
                "viewer_gain": outcome.get("viewer_gain"),
                "last_to_peak_ratio": outcome.get("last_to_peak_ratio"),
            })
        stats.sort(key=lambda row: row["peak"], reverse=True)
        for index, row in enumerate(stats, start=1):
            row["rank"] = index
        return stats

    def set_alert_state(self, alert_id, state):
        with self._connect() as db:
            db.execute("UPDATE alerts SET state=? WHERE id=?", (state, alert_id))

    def mark_delivered(self, alert_ids):
        with self._connect() as db:
            db.executemany(
                "UPDATE alerts SET delivered_at=? WHERE id=?", [(time.time(), item) for item in alert_ids]
            )

    def evaluation_summary(self):
        with self._connect() as db:
            alerts = db.execute(
                "SELECT alert_type, age, viewers, outcome_json FROM alerts WHERE startup=0"
            ).fetchall()
            pulls = db.execute(
                "SELECT source, completed_at FROM pulls WHERE status='success' ORDER BY source, completed_at"
            ).fetchall()
            eventual = db.execute(
                "SELECT m.session_id, m.above_at FROM milestones m JOIN outcomes o ON o.session_id=m.session_id "
                "WHERE m.milestone=500 AND m.below_at IS NOT NULL AND o.status='complete'"
            ).fetchall()
            covered = sum(
                db.execute(
                    "SELECT 1 FROM alerts WHERE session_id=? AND startup=0 AND alert_type!='Hot Now' "
                    "AND created_at<? LIMIT 1",
                    (row["session_id"], row["above_at"]),
                ).fetchone() is not None
                for row in eventual
            )
        hours = sum(
            later["completed_at"] - earlier["completed_at"]
            for earlier, later in zip(pulls, pulls[1:])
            if earlier["source"] == later["source"]
            and later["completed_at"] - earlier["completed_at"] <= COVERAGE_GAP_SECONDS
        ) / 3600
        groups = {}
        for alert in alerts:
            early = alert["age"] is not None and alert["age"] <= EARLY_AGE_SECONDS
            groups.setdefault((alert["alert_type"], "early" if early else "established/unknown"), []).append(alert)
        lines = []
        for (alert_type, stage), group in sorted(groups.items()):
            known = []
            for alert in group:
                outcome = json.loads(alert["outcome_json"] or "{}")
                future = (outcome.get("horizon_peaks") or {}).get(str(FOLLOWUP_SECONDS))
                if future is not None:
                    known.append((alert["viewers"], future, outcome))
            text = f"{alert_type} ({stage}): {len(group)} alerts, {len(known)} followed 30m"
            if known:
                worthwhile = sum(future >= max(now * 2, now + 100) for now, future, _ in known)
                lead = statistics.median(item[2]["seconds_to_peak"] for item in known) / 60
                gain = statistics.median(future - now for now, future, _ in known)
                text += f", {worthwhile / len(known):.0%} worthwhile, lead {lead:.0f}m, gain {gain:,.0f}"
            lines.append(text)
        if hours > 0:
            lines.append(f"Alerts per observed hour: {len(alerts) / hours:.1f}")
        if eventual:
            lines.append(f"Early coverage of 500+ breakouts: {covered}/{len(eventual)}")
        return "\n".join(lines) or "Not enough history to evaluate alerts yet."


class BackendClient:
    def __init__(self, module_root):
        self.module_root = Path(module_root)
        self.base_url = None
        self.process = None
        self.binary_path = None
        self.log_path = None
        self.log_file = None
        self.closing = False
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def connect(self):
        existing = os.environ.get("GOTIKTOKLIVE_API", "http://127.0.0.1:8080").rstrip("/")
        if self._is_ready(existing):
            self.base_url = existing
            return
        go = find_go_executable()
        directory = app_data_directory()
        self.binary_path = directory / f"gotiktoklive-ui-{os.getpid()}.exe"
        build = subprocess.run(
            [go, "build", "-o", str(self.binary_path), "./cmd/ui"],
            cwd=str(self.module_root),
            capture_output=True,
            text=True,
            timeout=180,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        if build.returncode != 0:
            output = (build.stdout + "\n" + build.stderr).strip()
            raise RuntimeError("Could not build the local Go feed service:\n" + output[-5000:])
        if self.closing:
            return
        self.log_path = directory / f"desktop-backend-{os.getpid()}.log"
        self.log_file = self.log_path.open("w", encoding="utf-8")
        self.base_url = self._start_backend()

    def _start_backend(self):
        last_error = "The local feed service did not become ready."
        for _ in range(4):
            if self.closing:
                break
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
                listener.bind(("127.0.0.1", 0))
                port = listener.getsockname()[1]
            address = f"127.0.0.1:{port}"
            self.process = subprocess.Popen(
                [str(self.binary_path), "-listen", address],
                cwd=str(self.module_root),
                stdin=subprocess.DEVNULL,
                stdout=self.log_file,
                stderr=subprocess.STDOUT,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            base_url = f"http://{address}"
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline and not self.closing:
                if self.process.poll() is not None:
                    last_error = self._read_startup_error()
                    break
                if self._is_ready(base_url):
                    return base_url
                time.sleep(0.1)
            else:
                last_error = self._read_startup_error()
            self._stop_process()
            if "listen tcp" not in last_error.lower():
                break
        raise RuntimeError("Could not start the local feed service:\n" + last_error)

    def _is_ready(self, base_url):
        try:
            data = self._request(base_url, "/api/state", method="GET", timeout=1)
            if not isinstance(data, dict) or not isinstance(data.get("tracked"), list) or not isinstance(data.get("blocked"), list):
                return False
            capabilities = self._request(base_url, "/api/capabilities", method="GET", timeout=1)
            return isinstance(capabilities, dict) and capabilities.get("buzzcast_latest") is True
        except (OSError, ValueError, urllib.error.URLError):
            return False

    def _request(self, base_url, path, method="GET", body=None, timeout=60):
        payload = None if body is None else json.dumps(body).encode("utf-8")
        request = urllib.request.Request(
            base_url + path, data=payload, method=method,
            headers={"Content-Type": "application/json"},
        )
        try:
            response = self.opener.open(request, timeout=timeout)
        except urllib.error.HTTPError as error:
            try:
                body_text = error.read().decode("utf-8", errors="replace").strip()
            except OSError:
                raise error
            if body_text:
                try:
                    error_data = json.loads(body_text)
                except json.JSONDecodeError:
                    detail = body_text
                else:
                    detail = (
                        str(error_data.get("error") or body_text)
                        if isinstance(error_data, dict) else body_text
                    )
                raise RuntimeError(f"{error}: {detail[:500]}") from error
            raise
        with response:
            return json.loads(response.read().decode("utf-8"))

    def pull(self, source=SOURCE_BUZZCAST, max_pages=MAX_PAGES):
        query = urllib.parse.urlencode({"max_pages": str(max_pages)})
        path = "/api/buzzcast/pull" if source == SOURCE_BUZZCAST else "/api/pull"
        return self._request(self.base_url, path + "?" + query, method="POST", body={}, timeout=180)

    def _read_startup_error(self):
        if self.log_file:
            self.log_file.flush()
        if not self.log_path or not self.log_path.exists():
            return "No backend log was produced."
        try:
            lines = self.log_path.read_text(encoding="utf-8", errors="replace").splitlines()
            return "\n".join(lines[-20:]) or "The backend exited without an error message."
        except OSError as error:
            return f"Could not read the backend log: {error}"

    def _stop_process(self):
        process, self.process = self.process, None
        if process and process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=5)

    def close(self):
        self.closing = True
        self._stop_process()
        if self.log_file:
            self.log_file.close()
            self.log_file = None
        for path in (self.log_path, self.binary_path):
            if path and path.exists():
                try:
                    path.unlink()
                except OSError:
                    pass
def avatar_url(payload):
    """Best picture URL in a feed payload, or None. Never touches the network."""
    candidates = []

    def walk(value, depth=0):
        if depth > 6 or len(candidates) > 200:
            return
        if isinstance(value, dict):
            for key, child in value.items():
                name = str(key).lower()
                if isinstance(child, str) and any(tag in name for tag in AVATAR_URL_KEYS):
                    if child.startswith("http"):
                        candidates.append((name, child))
                    elif child.startswith("//"):
                        candidates.append((name, "https:" + child))
                walk(child, depth + 1)
        elif isinstance(value, (list, tuple)):
            for child in value[:50]:
                walk(child, depth + 1)

    walk(payload)
    if not candidates:
        return None

    def rank(item):
        for index, tag in enumerate(AVATAR_URL_KEYS):
            if tag in item[0]:
                return index
        return len(AVATAR_URL_KEYS)

    return sorted(candidates, key=rank)[0][1]


def fetch_avatar(url, timeout=AVATAR_TIMEOUT_SECONDS):
    """Download one picture. Only ever called from the click handler's worker."""
    request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        data = response.read(AVATAR_MAX_BYTES + 1)
    if not data:
        raise RuntimeError("empty picture")
    if len(data) > AVATAR_MAX_BYTES:
        raise RuntimeError("picture too large")
    return data


def decode_avatar(data, display_size=AVATAR_DISPLAY_SIZE):
    """PNG/GIF bytes for tk.PhotoImage(data=...); JPEG/WebP need Pillow."""
    if data.startswith(b"\x89PNG\r\n\x1a\n") or data[:6] in (b"GIF87a", b"GIF89a"):
        return data
    try:
        import io
        from PIL import Image
    except ImportError as error:
        raise RuntimeError("Pillow is needed to show JPEG/WebP pictures") from error
    with Image.open(io.BytesIO(data)) as image:
        image.thumbnail((display_size, display_size))
        output = io.BytesIO()
        image.convert("RGBA").save(output, format="PNG")
        return output.getvalue()


class DesktopMonitor:
    # A friend must be missing this long before showing as offline.
    FRIEND_OFFLINE_GRACE_SECONDS = 60
    STATS_COLUMNS = (
        ("rank", "#", 40, True),
        ("identity", "IDENTITY", 120, False),
        ("source", "SOURCE", 96, False),
        ("bracket", "BRACKET", 70, False),
        ("age_at_peak", "AGE@PEAK", 78, True),
        ("duration", "DURATION", 84, True),
        ("peak", "PEAK", 70, True),
        ("max_interval", "MAX GAP", 78, True),
        ("peak_vpm", "PEAK VPM", 78, True),
        ("trend_vpm", "TREND VPM", 82, True),
        ("accel", "ACCEL", 70, True),
        ("milestones", "MILESTONES", 96, False),
        ("obs_count", "OBS", 50, True),
        ("status", "STATUS", 80, False),
    )

    def __init__(self, root):
        self.root = root
        self.module_root = Path(__file__).resolve().parent
        self.backend = None
        self.connecting = None
        self.closed = False
        self.ui_queue = queue.Queue()

        self.current_source = SOURCE_BUZZCAST
        self.state = {
            source: {"streams": [], "rows": {}, "last_success_at": None, "error": None, "collected": 0}
            for source in SOURCES
        }
        self.in_flight = set()
        self.after_ids = {}
        self.visible_rooms = {}
        self.hit_notified = set()
        self.rarity_hit_notified = set()
        self.opened_stream_demotions = {}
        self.previously_watched = {}
        self.down_strikes = {source: {} for source in SOURCES}
        self.render_pending = False

        self.friends = {}
        self.friend_keys = set()
        self.blocked_keys = set()
        self.friend_seen = {}
        self.flash = {}
        self.flash_timer = None

        self.history_window = None
        self.alerts_loading = False
        self.alert_records = {}
        self.stats_window = None
        # Profile pictures: fetched only on click, cached per creator.
        self.picture_detached_var = tk.BooleanVar(value=True)
        self.picture_window = None
        self.picture_window_label = None
        self.picture_frame = None
        self.picture_frame_label = None
        self.picture_label = None
        self.picture_mode = None
        self.picture_title = "Profile picture"
        self.avatar_cache = {}
        self.avatar_in_flight = set()
        self.avatar_selected_key = None
        self.stats_loading = False
        self.stats_records = []
        self.stats_sort_key = "peak"
        self.stats_sort_reverse = True
        self.tooltip = None
        self.tooltip_label = None
        self.friend_note_tooltip_key = None

        self.source_var = tk.StringVar(value=SOURCE_BUZZCAST)
        self.blacklist_var = tk.BooleanVar(value=True)
        self.emoji_filter_var = tk.BooleanVar(value=False)
        self.cutoff_var = tk.BooleanVar(value=False)
        self.purge_var = tk.StringVar(value="2")
        self.topmost_var = tk.BooleanVar(value=True)
        self.auto_refresh_var = tk.BooleanVar(value=True)
        self.max_followers_var = tk.StringVar(value="0")
        self.refresh_seconds_var = tk.StringVar(value=str(DEFAULT_REFRESH_SECONDS))
        self.pages_var = tk.StringVar(value=str(MAX_PAGES))
        self.gold_only_var = tk.BooleanVar(value=True)
        self.early_rocket_var = tk.BooleanVar(value=True)
        self.diagnostic_var = tk.BooleanVar(value=False)
        self.match_time_of_day_var = tk.BooleanVar(value=False)
        self.diag_enabled = False

        self.histories = {}
        self.history_errors = {}
        self.r2_errors = {source: {"baseline": None, "log": None} for source in SOURCES}
        for source, name in ((SOURCE_BUZZCAST, HISTORY_BUZZCAST_DB), (SOURCE_TIKTOK, HISTORY_TIKTOK_DB)):
            try:
                self.histories[source] = HistoryStore(app_data_directory() / name)
                if self.histories[source]._r2_log_load_error:
                    self.r2_errors[source]["log"] = (
                        f"Could not read r2_log_v2.csv: {self.histories[source]._r2_log_load_error}"
                    )
            except (OSError, RuntimeError, sqlite3.Error) as error:
                self.histories[source] = None
                self.history_errors[source] = str(error)

        friend_error = None
        try:
            self.friend_store = IdentityStore(
                app_data_directory() / FRIENDS_DB,
                legacy_path=app_data_directory() / HISTORY_BUZZCAST_DB,
            )
        except (OSError, sqlite3.Error) as error:
            self.friend_store = None
            friend_error = str(error)

        root.title("LIVE Monitor")
        root.geometry("720x860")
        root.minsize(650, 600)
        root.attributes("-topmost", True)
        root.protocol("WM_DELETE_WINDOW", self.close)
        self._configure_style()
        self._build_widgets()
        # Detached by default; untick 'Detach picture' at any time to dock it.
        self._ensure_picture_container()
        if friend_error:
            self.status_label.configure(text=f"Friends unavailable: {friend_error}")
        self.reload_friends()
        for var in (self.max_followers_var, self.purge_var):
            var.trace_add("write", lambda *_: self.request_render())

        # One history thread per source. Scoring never delays a pull.
        self.history_queues = {}
        for source in SOURCES:
            if self.histories[source]:
                self.history_queues[source] = queue.Queue(maxsize=1)
                # Thresholds and the R2 reference are built once, here at launch.
                threading.Thread(target=self._history_worker, args=(source,), daemon=True).start()
                self._start_r2_refresh(source)
        threading.Thread(target=self._connect_backend, daemon=True).start()
        self.root.after(30, self._drain_ui_queue)
        self.root.after(1000, self._tick)

    # ---------- thread plumbing ----------
    def _post(self, function, *args):
        self.ui_queue.put((function, args))

    def _drain_ui_queue(self):
        if self.closed:
            return
        # Re-arm first so one failing callback cannot stop the app updating.
        self.root.after(30, self._drain_ui_queue)
        for _ in range(self.ui_queue.qsize()):
            function, args = self.ui_queue.get()
            function(*args)

    def _background(self, work, done):
        def run():
            try:
                result, error = work(), None
            except Exception as failure:
                result, error = None, str(failure)
            self._post(done, result, error)

        threading.Thread(target=run, daemon=True).start()

    def _diag(self, message):
        if self.diag_enabled:
            print(f"[DIAG] {message}", flush=True)

    # ---------- layout ----------
    def _configure_style(self):
        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background="#101116")
        style.configure("TLabel", background="#101116", foreground="#e7e7ec")
        style.configure("TCheckbutton", background="#101116", foreground="#e7e7ec")
        style.configure("TButton", padding=(8, 4))
        style.configure(
            "Treeview", background="#191a21", fieldbackground="#191a21",
            foreground="#f3f4f6", rowheight=27, borderwidth=0,
        )
        style.configure(
            "Treeview.Heading", background="#292a33", foreground="#f3f4f6",
            font=("Segoe UI", 9, "bold"),
        )
        style.map("Treeview", background=[("selected", "#414250")])

    def _row(self, parent):
        frame = ttk.Frame(parent)
        frame.pack(fill="x", pady=(5, 0))
        return frame

    def _check(self, parent, text, variable, command):
        ttk.Checkbutton(parent, text=text, variable=variable, command=command).pack(side="left", padx=(0, 12))

    def _set_match_time_of_day(self):
        enabled = bool(self.match_time_of_day_var.get())
        for store in self.histories.values():
            if store is not None:
                store.match_time_of_day = enabled

    def _build_widgets(self):
        outer = ttk.Frame(self.root, padding=10)
        outer.pack(fill="both", expand=True)

        header = self._row(outer)
        ttk.Label(header, text="LIVE Monitor", font=("Segoe UI", 15, "bold")).pack(side="left")
        ttk.Checkbutton(
            header, text="Always on top", variable=self.topmost_var, command=self.set_topmost
        ).pack(side="right")

        row = self._row(outer)
        ttk.Label(row, text="Feed").pack(side="left")
        feed = ttk.Combobox(row, textvariable=self.source_var, values=SOURCES, state="readonly", width=16)
        feed.pack(side="left", padx=(6, 12))
        feed.bind("<<ComboboxSelected>>", self.provider_changed)

        row = self._row(outer)
        ttk.Label(row, text="Max followers").pack(side="left")
        ttk.Entry(row, textvariable=self.max_followers_var, width=8).pack(side="left", padx=(4, 10))
        ttk.Label(row, text="Refresh s").pack(side="left")
        refresh = ttk.Entry(row, textvariable=self.refresh_seconds_var, width=5)
        refresh.pack(side="left", padx=(4, 10))
        refresh.bind("<Return>", lambda _event: self._normalize_refresh())
        refresh.bind("<FocusOut>", lambda _event: self._normalize_refresh())
        ttk.Label(row, text="Pages").pack(side="left")
        pages = ttk.Entry(row, textvariable=self.pages_var, width=5)
        pages.pack(side="left", padx=(4, 0))
        pages.bind("<Return>", lambda _event: self._normalize_pages())
        pages.bind("<FocusOut>", lambda _event: self._normalize_pages())

        row = self._row(outer)
        self._check(row, "Blacklist mode", self.blacklist_var, self.request_render)
        self._check(row, "Hide emoji names", self.emoji_filter_var, self.request_render)
        self._check(row, "7m cutoff", self.cutoff_var, self.request_render)
        ttk.Label(row, text="Purge after").pack(side="left")
        ttk.Entry(row, textvariable=self.purge_var, width=3).pack(side="left", padx=4)
        ttk.Label(row, text="down moves").pack(side="left")

        row = self._row(outer)
        self._check(row, "Gold+ only", self.gold_only_var, self.request_render)
        self._check(row, "Early Rockets (green)", self.early_rocket_var, self.request_render)
        self._check(row, "Diagnostics", self.diagnostic_var, self._toggle_diag)
        self._check(row, "Match time of day", self.match_time_of_day_var, self._set_match_time_of_day)

        row = self._row(outer)
        self._check(row, "Auto", self.auto_refresh_var, self.reschedule_all)
        self._check(row, "Detach picture", self.picture_detached_var, self._set_picture_detached)
        self.pull_button = ttk.Button(row, text="Pull now", command=self.pull_now, state="disabled")
        self.pull_button.pack(side="left")
        ttk.Button(row, text="Alerts", command=self.show_alert_history).pack(side="right")
        ttk.Button(row, text="Stats", command=self.show_stats_window).pack(side="right", padx=4)

        self.hit_label = ttk.Label(
            outer, text="HIT ALERTS: 100+ viewers", foreground="#ff758d",
            font=("Segoe UI", 9, "bold"), wraplength=470,
        )
        self.hit_label.pack(fill="x", pady=6)

        # Bottom widgets are packed first so the main table cannot push them off.
        self.status_label = ttk.Label(outer, text="Starting local feed service…", wraplength=470)
        self.status_label.pack(side="bottom", fill="x", pady=(4, 0))

        lists_panel = ttk.Frame(outer)
        lists_panel.pack(side="bottom", fill="x")
        friends_panel = ttk.Frame(lists_panel)
        friends_panel.pack(side="left", fill="both", expand=True)
        ttk.Label(friends_panel, text="Friends: double-click to open, right-click to manage").pack(
            fill="x", pady=(0, 3)
        )
        self.friends_tree = ttk.Treeview(
            friends_panel, columns=("name", "status"), show="headings",
            selectmode="browse", height=6,
        )
        for name, title, width in (("name", "NAME", 110), ("status", "STATUS", 68)):
            self.friends_tree.heading(name, text=title)
            self.friends_tree.column(name, width=width, minwidth=width, anchor="w", stretch=False)
        self.friends_tree.tag_configure("online", foreground="#53c8ff")
        self.friends_tree.tag_configure("offline", foreground="#b7bac4")
        self.friends_tree.tag_configure("blocked", foreground="#ff6b6b")
        self.friends_tree.tag_configure("flash_on", background=FRIEND_FLASH_BG_ON, foreground="#101116")
        self.friends_tree.tag_configure("flash_off", background=FRIEND_FLASH_BG_OFF)
        self.friends_tree.bind("<Double-1>", self.open_friend_stream)
        self.friends_tree.bind("<Button-3>", self.show_friend_menu)
        self.friends_tree.bind("<Motion>", self._show_friend_notes)
        self.friends_tree.bind("<Leave>", self._hide_tooltip)
        scroll = ttk.Scrollbar(friends_panel, orient="vertical", command=self.friends_tree.yview)
        self.friends_tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.friends_tree.pack(side="left", fill="x", expand=True)

        watched_panel = ttk.Frame(lists_panel)
        watched_panel.pack(side="left", fill="both", expand=True, padx=(10, 0))
        ttk.Label(
            watched_panel,
            text="Previously watched (10 min): right-click to add friend",
        ).pack(fill="x", pady=(0, 3))
        self.previously_watched_tree = ttk.Treeview(
            watched_panel, columns=("name",), show="headings",
            selectmode="browse", height=6,
        )
        self.previously_watched_tree.heading("name", text="NAME")
        self.previously_watched_tree.column("name", width=190, minwidth=110, anchor="w", stretch=True)
        self.previously_watched_tree.bind("<Button-3>", self.show_previously_watched_menu)
        watched_scroll = ttk.Scrollbar(
            watched_panel, orient="vertical", command=self.previously_watched_tree.yview
        )
        self.previously_watched_tree.configure(yscrollcommand=watched_scroll.set)
        watched_scroll.pack(side="right", fill="y")
        self.previously_watched_tree.pack(side="left", fill="x", expand=True)

        self.stats_label = ttk.Label(outer, text="No data yet.", wraplength=470)
        self.stats_label.pack(side="bottom", fill="x", pady=(4, 4))

        table = ttk.Frame(outer)
        table.pack(fill="both", expand=True)
        self.leaderboard_panels = []
        r1r2_panel = ttk.Frame(table)
        r1r2_panel.pack(side="left", fill="both", expand=True)
        self.leaderboard_panels.append(r1r2_panel)
        ttk.Label(r1r2_panel, text="R1 / R2").pack(fill="x", pady=(0, 3))
        columns = ("creator", "rarity", "r2", "momentum", "viewers", "duration", "followers")
        self.tree = ttk.Treeview(r1r2_panel, columns=columns, show="headings", selectmode="browse")
        for name, title, width in (
            ("creator", "LIVE", 116), ("rarity", "R1", 60), ("r2", "R2", 68), ("momentum", "MOM", 68),
            ("viewers", "VIEWERS", 78),
            ("duration", "DURATION", 76), ("followers", "FOLLOWERS", 86),
        ):
            self.tree.heading(name, text=title)
            self.tree.column(
                name, width=width, minwidth=48, stretch=name == "creator",
                anchor="w" if name == "creator" else "e",
            )
        for tag, colour in (
            ("quiet", "#b7bac4"), ("hit", "#53c8ff"), ("high", "#ffc857"), ("top", "#ff718a"),
            ("rarity_muted", RARITY_GREY), ("rarity_blue", RARITY_BLUE), ("rarity_gold", RARITY_GOLD),
            ("rarity_cyan", RARITY_CYAN), ("rarity_coral", RARITY_CORAL), ("rarity_violet", RARITY_VIOLET),
        ):
            self.tree.tag_configure(tag, foreground=colour)
        self.tree.tag_configure("rarity_early_rocket", background=EARLY_ROCKET_BG)
        self.tree.configure(displaycolumns=("creator", "rarity", "r2", "momentum"))
        self.tree.column("creator", width=135, stretch=False)
        self.tree.bind("<Double-1>", self.open_selected_stream)
        self.tree.bind("<Button-1>", self.on_profile_click)
        self.tree.bind("<Button-3>", self.show_identity_menu)
        self.tree.bind("<Motion>", self._show_tooltip)
        self.tree.bind("<Leave>", self._hide_tooltip)

        scroll = ttk.Scrollbar(r1r2_panel, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.tree.pack(side="left", fill="both", expand=True)
        self.viewers_tree = self._build_compact_leaderboard(
            table, "Viewers", ("creator", "viewers"),
            (("creator", "LIVE", 135), ("viewers", "VIEWERS", 72)),
        )
        self.viewers_tree.bind("<Double-1>", self.open_selected_stream)
        self.viewers_tree.bind("<Button-1>", self.on_profile_click)
        self.viewers_tree.bind("<Button-3>", self.show_identity_menu)

    def _build_compact_leaderboard(self, parent, title, columns, headings):
        panel = ttk.Frame(parent)
        panel.pack(side="left", fill="both", expand=True, padx=(6, 0))
        self.leaderboard_panels.append(panel)
        ttk.Label(panel, text=title).pack(fill="x", pady=(0, 3))
        tree = ttk.Treeview(panel, columns=columns, show="headings", selectmode="browse")
        for name, heading, width in headings:
            tree.heading(name, text=heading)
            tree.column(
                name, width=width, minwidth=48, stretch=name == "creator",
                anchor="w" if name == "creator" else "e",
            )
        for tag, colour in (
            ("quiet", "#b7bac4"), ("hit", "#53c8ff"), ("high", "#ffc857"), ("top", "#ff718a"),
            ("rarity_muted", RARITY_GREY), ("rarity_blue", RARITY_BLUE), ("rarity_gold", RARITY_GOLD),
            ("rarity_cyan", RARITY_CYAN), ("rarity_coral", RARITY_CORAL), ("rarity_violet", RARITY_VIOLET),
        ):
            tree.tag_configure(tag, foreground=colour)
        scroll = ttk.Scrollbar(panel, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        tree.pack(side="left", fill="both", expand=True)
        return tree

    def set_topmost(self):
        self.root.attributes("-topmost", bool(self.topmost_var.get()))

    def _toggle_diag(self):
        self.diag_enabled = bool(self.diagnostic_var.get())

    # ---------- backend and pulling ----------
    def _connect_backend(self):
        client = BackendClient(self.module_root)
        self.connecting = client
        try:
            client.connect()
        except Exception as error:
            client.close()
            self._post(self._startup_failed, str(error))
            return
        if self.closed:
            client.close()
            return
        self._post(self._backend_ready, client)

    def _backend_ready(self, client):
        self.backend = client
        self.pull_button.configure(state="normal")
        self.status_label.configure(text="Connected. Pulling LIVE streams…")
        self.pull_now()

    def _startup_failed(self, message):
        self.status_label.configure(text="Could not connect to the LIVE feed service.")
        messagebox.showerror("LIVE Monitor", message, parent=self.root)

    def pull_now(self):
        for source in SOURCES:
            self._start_pull(source)

    def _cancel_scheduled(self, source):
        after_id = self.after_ids.pop(source, None)
        if after_id is not None:
            self.root.after_cancel(after_id)

    def _schedule(self, source, seconds):
        self._cancel_scheduled(source)
        if self.auto_refresh_var.get() and not self.closed:
            self.after_ids[source] = self.root.after(max(1, int(seconds * 1000)), self._start_pull, source)

    def reschedule_all(self):
        for source in SOURCES:
            if source in self.in_flight:
                continue
            failed = self.state[source]["error"]
            delay = max(self.refresh_seconds(), RETRY_BACKOFF_SECONDS if failed else 0)
            self._schedule(source, delay)

    def _start_pull(self, source):
        if self.closed or self.backend is None or source in self.in_flight:
            return
        self._cancel_scheduled(source)
        self.in_flight.add(source)
        # Tk variables are read here, on the main thread.
        args = (source, self.max_pages(), bool(self.blacklist_var.get()))
        threading.Thread(target=self._pull_worker, args=args, daemon=True).start()

    def _pull_worker(self, source, max_pages, blacklist):
        started = time.time()
        data, failure = None, None
        try:
            data = self.backend.pull(source, max_pages=max_pages)
            data["streams"] = sorted(
                data.get("streams") or [],
                key=lambda stream: room_viewers(stream_room(stream, source)), reverse=True,
            )
        except Exception as error:
            data, failure = None, str(error)
        elapsed = time.time() - started
        jobs = self.history_queues.get(source)
        if jobs is not None:
            # If history is behind, replace the waiting job with the newest one.
            try:
                jobs.get_nowait()
                self._diag(f"{source}: history busy, skipped one older pull")
            except queue.Empty:
                pass
            jobs.put((data, failure, started, blacklist, max_pages))
        self._post(self._on_pull, source, data, failure, elapsed)

    def _history_worker(self, source):
        store, jobs = self.histories[source], self.history_queues[source]
        try:
            result = store.prime_baselines(source)
            self._diag(
                f"{source}: baselines frozen in {result['elapsed']:.1f}s "
                f"({result['windows']} windows, {result['distributions']} distributions)"
            )
        except Exception as error:
            self._diag(f"{source}: baseline prime failed: {error}")
        while True:
            data, failure, started, blacklist, max_pages = jobs.get()
            began = time.time()
            try:
                if failure is None:
                    report = store.record_success(source, data, started, blacklist=blacklist, max_pages=max_pages)
                    report["streams"] = data["streams"]
                    self._post(self._on_report, source, report, time.time() - began)
                else:
                    store.record_failure(source, started, failure, max_pages=max_pages)
                store.update_outcomes()
                self._post(self.history_errors.pop, source, None)
            except Exception as error:
                self._post(self._on_history_error, source, str(error), data["streams"] if data else None)

    def _start_r2_refresh(self, source):
        store = self.histories[source]

        def run():
            try:
                result, error = store.refresh_r2_reference(source), None
            except Exception as failure:
                result, error = None, str(failure)
            self._post(self._on_r2_refresh, source, result, error)

        threading.Thread(target=run, daemon=True).start()

    def _on_r2_refresh(self, source, result, error):
        self.r2_errors[source]["baseline"] = error
        if error:
            self.update_stats_line()
            return
        if result is not None:
            self._diag(
                f"{source}: R2 reference {result['streams']:,} streams, "
                f"{result['elapsed']:.2f}s"
            )
        self.histories[source].refresh_live_r2_scores(self.state[source]["rows"])
        if source == self.current_source:
            self.request_render()
        self.update_stats_line()

    def _on_pull(self, source, data, failure, elapsed):
        self.in_flight.discard(source)
        state = self.state[source]
        self._diag(f"{source}: pull {elapsed:.2f}s" + (f" FAILED {failure}" if failure else ""))
        state["error"] = failure
        if failure:
            self._schedule(source, max(self.refresh_seconds(), RETRY_BACKOFF_SECONDS))
        else:
            state["last_success_at"] = time.time()
            self._schedule(source, self.refresh_seconds())
            if self.histories[source] is None:
                self._apply_streams(source, data["streams"])
                self.deliver_fallback_hits(source)
                if source == self.current_source:
                    self.request_render()
        self.update_stats_line()

    def _on_report(self, source, report, elapsed):
        self._diag(f"{source}: history {elapsed:.2f}s, {len(report['rows'])} rows")
        state = self.state[source]
        state["rows"] = report["rows"]
        self._apply_streams(source, report["streams"])
        state["collected"] = report["sessions_collected"]
        if report["r2_log_errors"]:
            self.r2_errors[source]["log"] = "; ".join(report["r2_log_errors"])
        elif not self.histories[source]._r2_log_load_error:
            self.r2_errors[source]["log"] = None
        strikes = self.down_strikes[source]
        visibility = {}
        for stream in state["streams"]:
            room = stream_room(stream, source)
            visibility[room_identifier(room, stream)] = self._visibility(source, stream, room)
        surges = set()
        for room_id, row in report["rows"].items():
            if row.get("new_surge"):
                surges.add(visibility.get(room_id))
            delta = row["features"].get("delta_since_last")
            if delta:
                strikes[room_id] = strikes.get(room_id, 0) + 1 if delta < 0 else 0
        if source == self.current_source:
            if "shown" in surges:
                play_surge_sound()
            if "emoji" in surges:
                play_emoji_sound()
        self.deliver_alerts(source, report["alerts"])
        self.check_rarity_hits(source)
        self.update_stats_line()
        if source == self.current_source:
            self.request_render()
        if report["alerts"] and self.history_window is not None and self.history_window.winfo_exists():
            self.refresh_alert_history()

    def _apply_streams(self, source, streams):
        self.state[source]["streams"] = streams
        self.update_online(source)
    def _on_history_error(self, source, message, streams):
        if streams is not None:
            self._apply_streams(source, streams)
            self.request_render()
        self.history_errors[source] = message
        self.deliver_fallback_hits(source)
        self.update_stats_line()

    # ---------- filtering and alerts ----------
    def _visibility(self, source, stream, room):
        if not self._is_hidden(source, stream, room):
            return "shown"
        if not self._is_hidden(source, stream, room, ignore_emoji=True):
            return "emoji"
        return "hidden"
    def _is_hidden(self, source, stream, room, ignore_emoji=False):
        identity = identity_from_stream(source, stream, room)
        if identity[0] in self.blocked_keys:
            return True
        if not ignore_emoji and self.emoji_filter_var.get() and contains_emoji(identity[1]):
            return True
        if (self.blacklist_var.get() and source == SOURCE_BUZZCAST
                and is_blacklisted_title(stream_title(stream, room))):
            return True
        return not passes_follower_limit(room_followers(room), self.maximum_followers())

    def _bell(self):
        try:
            self.root.bell()
        except tk.TclError:
            pass

    def deliver_alerts(self, source, alerts):
        shown, emoji = [], []
        for alert in alerts:
            if alert["startup"]:
                continue
            key = make_identity_key(source, alert["handle"], alert["nickname"])
            blacklisted = (self.blacklist_var.get() and source == SOURCE_BUZZCAST
                           and is_blacklisted_title(alert["title"]))
            if (key in self.blocked_keys or blacklisted
                    or not passes_follower_limit(alert["followers"], self.maximum_followers())):
                continue
            hidden = self.emoji_filter_var.get() and contains_emoji(alert["creator"])
            (emoji if hidden else shown).append(alert)
        if emoji:
            play_emoji_sound()
        if shown:
            order = {"Early Rocket": 0, "Breakout": 1, "Rising Fast": 2, "Hot Now": 3}
            top = min(shown, key=lambda alert: (order[alert["type"]], -alert["viewers"]))
            extra = f" · +{len(shown) - 1} more in Alerts" if len(shown) > 1 else ""
            self.hit_label.configure(
                text=f"{source} {top['type'].upper()} [{top['confidence']}]: "
                     f"{top['creator']} · {top['reason']}{extra}"
            )
            self._bell()
        ids = [alert["id"] for alert in shown + emoji]
        if ids:
            store = self.histories[source]
            self._background(lambda: store.mark_delivered(ids), lambda _result, _error: None)
    def deliver_fallback_hits(self, source):
        hits = []
        emoji_hit = False
        for stream in self.state[source]["streams"]:
            room = stream_room(stream, source)
            key = f"{source}:{room_identifier(room, stream)}"
            if key in self.hit_notified or room_viewers(room) < HIT_VIEWERS:
                continue
            status = self._visibility(source, stream, room)
            if status == "hidden":
                continue
            self.hit_notified.add(key)
            if status == "emoji":
                emoji_hit = True
            else:
                hits.append(identity_from_stream(source, stream, room)[1])
        if hits:
            self.hit_label.configure(text=f"{source} PROVISIONAL HITS: {', '.join(hits[:5])}")
            self._bell()
        if emoji_hit:
            play_emoji_sound()

    def check_rarity_hits(self, source):
        """Play the hit sound for 1-in-1000+ rarity, whether the stream is growing or not.
        Growing streams show as violet/coral in the table, so the sound cannot be tied
        to the cyan band."""
        hits = []
        emoji_hit = False
        rows = self.state[source]["rows"]
        for stream in self.state[source]["streams"]:
            room = stream_room(stream, source)
            identifier = room_identifier(room, stream)
            key = f"{source}:{identifier}"
            row = rows.get(identifier)
            if not row or key in self.rarity_hit_notified:
                continue
            status = self._visibility(source, stream, room)
            if status == "hidden":
                continue
            rarity = self.best_rarity(row["assessment"])[1]
            if not rarity or rarity["support"] is None or rarity["support"] < MIN_SUPPORT:
                continue
            odds = (rarity["support"] + 1) / (rarity["exceeding"] + 1)
            if odds < HIT_ODDS:
                continue
            self.rarity_hit_notified.add(key)
            if status == "emoji":
                emoji_hit = True
            else:
                hits.append(identity_from_stream(source, stream, room)[1])
        if hits:
            self.hit_label.configure(text=f"{source} 1 IN {HIT_ODDS}+ HIT: {', '.join(hits[:5])}")
            play_hit_sound()
            self._bell()
        if emoji_hit:
            play_emoji_sound()

    # ---------- main table ----------
    def request_render(self):
        if not self.render_pending and not self.closed:
            self.render_pending = True
            self.root.after_idle(self.render_streams)

    def best_rarity(self, assessment):
        best = (None, None)
        best_score = None
        for name in ("level", "velocity", "acceleration", "milestone"):
            result = assessment.get(name)
            if not result:
                continue
            score = rarity_score(result.get("support"), result.get("exceeding"))
            if score is not None and (best_score is None or score > best_score):
                best, best_score = (name, result), score
        return best

    def _has_current_surge(self, source, identifier):
        row = self.state[source]["rows"].get(identifier)
        current = row.get("r2", {}).get("current") if row else None
        return current is not None and current >= SURGE_MIN_ODDS

    def _is_temporarily_demoted(self, source, identifier):
        return self.opened_stream_demotions.get((source, identifier), 0) > time.monotonic()

    def _expire_opened_stream_demotions(self):
        now = time.monotonic()
        expired = [
            key for key, expires_at in self.opened_stream_demotions.items()
            if expires_at <= now
        ]
        for key in expired:
            del self.opened_stream_demotions[key]
        return bool(expired)

    def _ranked_streams(self, source):
        ranked = []
        rows = self.state[source]["rows"]
        for stream in self.state[source]["streams"]:
            identifier = room_identifier(stream_room(stream, source), stream)
            row = rows.get(identifier)
            if not row:
                continue
            trend = row["features"]["trend_vpm"] or 0
            rarity = self.best_rarity(row["assessment"])[1]
            r1_score = rarity_score(rarity["support"], rarity["exceeding"]) if rarity else 0
            r2_current = row.get("r2", {}).get("current")
            r2_score = math.log10(r2_current) if r2_current and r2_current > 0 else 0
            score = max(r1_score or 0, r2_score)
            surge = r2_current is not None and r2_current >= SURGE_MIN_ODDS
            alerted = bool(row["reason"]) and not row["reason"].endswith("viewers (fixed threshold)")
            priority = alerted or row["early_rocket"]
            if surge or priority or trend > 0 or score >= 1.0:
                ranked.append((
                    (not self._is_temporarily_demoted(source, identifier), surge, priority, score, trend),
                    stream,
                ))
        ranked.sort(key=lambda entry: entry[0], reverse=True)
        return [stream for _, stream in ranked]

    def _build_row(self, source, stream, room, identifier, rising):
        row = self.state[source]["rows"].get(identifier)
        features = row["features"] if row else {}
        trend = features.get("trend_vpm")
        if trend is None:
            trend = features.get("vpm_recent")
        rarity = self.best_rarity(row["assessment"])[1] if row else None
        text, r1_band = "—", None
        r2 = row.get("r2", {}) if row else {}
        r2_current = r2.get("current")
        r2_text = odds_value(r2_current) if r2_current is not None else "—"
        momentum = (row["assessment"].get("momentum") if row else None) or {}
        momentum_text = rarity_value(momentum.get("support"), momentum.get("exceeding")) or "—"
        if rarity:
            text = rarity_value(rarity["support"], rarity["exceeding"])
            r1_band = rarity_band(rarity["support"], rarity["exceeding"], trend is not None and trend > 0)
        r2_band = r2_rarity_band(r2_current) if r2_current is not None else None
        combined_band = r1_band
        if r2_band is not None:
            r1_odds = (
                (rarity["support"] + 1) / (rarity["exceeding"] + 1)
                if rarity else None
            )
            if r1_odds is None or r2_current > r1_odds:
                combined_band = r2_band
        surging = r2_current is not None and r2_current >= SURGE_MIN_ODDS
        rocket = bool(rising and row and row["early_rocket"] and self.early_rocket_var.get())
        if (rising and self.gold_only_var.get() and not rocket and not surging
                and combined_band in (None, RARITY_BLUE, RARITY_GREY)):
            return None

        viewers = room_viewers(room)
        viewer_text = "?" if optional_int(room.get("user_count")) is None else f"{viewers:,}"

        if rising:
            tags = (RARITY_TAG_BY_COLOR.get(combined_band, "rarity_muted"),)
            if rocket:
                tags += ("rarity_early_rocket",)
        else:
            tags = (viewer_band(viewers),)

        owner = room.get("owner") or {}
        creator = owner.get("display_id") or owner.get("nickname") or "Unknown"
        followers = room_followers(room)
        values = (
            f"@{creator}" if source == SOURCE_TIKTOK else creator,
            text,
            r2_text,
            momentum_text,
            viewer_text,
            duration_text(room.get("start_time")),
            "?" if followers is None else f"{followers:,}",
        )
        return values, tags

    def render_streams(self):
        self.render_pending = False
        if self.closed:
            return
        source = self.current_source
        prefix = "buzzcast-" if source == SOURCE_BUZZCAST else "tiktok-"
        threshold = self.purge_down_threshold()
        main, main_rooms = self._build_r1r2_leaderboard(source, prefix, threshold)
        viewers, viewer_rooms = self._build_simple_leaderboard(source, prefix, threshold)
        self._sync_leaderboard(self.tree, main)
        self._sync_leaderboard(self.viewers_tree, viewers)
        self.visible_rooms = {**main_rooms, **viewer_rooms}
        if time.monotonic() >= getattr(self, "notice_until", 0):
            self.status_label.configure(
                text=f"{len(self.visible_rooms)} shown / {len(self.state[source]['streams'])} active"
            )
    def _build_r1r2_leaderboard(self, source, prefix, threshold):
        desired = {}
        rooms = {}
        for stream in self._ranked_streams(source):
            room = stream_room(stream, source)
            identifier = room_identifier(room, stream)
            iid = prefix + identifier
            if not identifier or iid in desired or self._is_hidden(source, stream, room):
                continue
            surging = self._has_current_surge(source, identifier)
            if threshold and not surging and self.down_strikes[source].get(identifier, 0) >= threshold:
                continue
            built = self._build_row(source, stream, room, identifier, True)
            if built is None:
                continue
            if not surging and self.cutoff_var.get() and len(desired) >= CUTOFF_TOP_N:
                start = epoch_seconds(room.get("start_time"))
                if start is not None and time.time() - start > CUTOFF_AGE_SECONDS:
                    continue
            desired[iid] = built
            rooms[iid] = room
        return desired, rooms

    def _build_simple_leaderboard(self, source, prefix, threshold):
        desired, rooms = {}, {}
        ranked = sorted(
            self.state[source]["streams"],
            key=lambda stream: room_viewers(stream_room(stream, source)), reverse=True,
        )
        for stream in ranked:
            room = stream_room(stream, source)
            identifier = room_identifier(room, stream)
            iid = prefix + identifier
            if not identifier or iid in desired or self._is_hidden(source, stream, room):
                continue
            surging = self._has_current_surge(source, identifier)
            if threshold and not surging and self.down_strikes[source].get(identifier, 0) >= threshold:
                continue
            owner = room.get("owner") or {}
            creator = owner.get("display_id") or owner.get("nickname") or "Unknown"
            if source == SOURCE_TIKTOK:
                creator = f"@{creator}"
            value = "?" if optional_int(room.get("user_count")) is None else f"{room_viewers(room):,}"
            desired[iid] = ((creator, value), (viewer_band(room_viewers(room)),))
            rooms[iid] = room
        return desired, rooms
    @staticmethod
    def _sync_leaderboard(tree, desired):
        # Update in place so selection and scroll position survive refreshes.
        existing = set(tree.get_children())
        for iid in existing - set(desired):
            tree.delete(iid)
        for index, (iid, (values, tags)) in enumerate(desired.items()):
            if iid in existing:
                tree.item(iid, values=values, tags=tags)
                tree.move(iid, "", index)
            else:
                tree.insert("", index, iid=iid, values=values, tags=tags)

    def provider_changed(self, _event=None):
        self.current_source = self.source_var.get()
        self._hide_tooltip()
        self.request_render()

    # ---------- tooltip ----------
    def _show_tooltip(self, event):
        tree = event.widget
        column = tree.identify_column(event.x)
        iid = tree.identify_row(event.y)
        if not iid or not column:
            self._hide_tooltip()
            return
        row = self.state[self.current_source]["rows"].get(iid.split("-", 1)[1])
        column_id = tree.column(column, "id")
        if not row or column_id not in ("rarity", "r2", "momentum"):
            self._hide_tooltip()
            return
        name, result = None, None
        if column_id == "rarity":
            name, result = self.best_rarity(row["assessment"])
        elif column_id == "momentum":
            name, result = "momentum", row["assessment"].get("momentum")
        if column_id != "r2" and not result:
            self._hide_tooltip()
            return
        if self.tooltip is None:
            self.tooltip = tk.Toplevel(self.root)
            self.tooltip.wm_overrideredirect(True)
            self.tooltip.wm_attributes("-topmost", True)
            self.tooltip_label = ttk.Label(
                self.tooltip, justify="left", wraplength=280, background="#1f2330",
                foreground="#e8eaf0", padding=(6, 4), borderwidth=1, relief="solid",
            )
            self.tooltip_label.pack()
        if column_id == "r2":
            r2 = row.get("r2", {})
            current = r2.get("current")
            jump = r2.get("jump") or 0
            text = f"R2 current: {odds_value(current) if current is not None else '—'}"
            if jump > 0:
                text += f"\nJump: {jump:.2f}x"
            self.tooltip_label.configure(text=text, foreground=r2_rarity_band(current))
        else:
            self.tooltip_label.configure(
                text=rarity_tooltip(result, RARITY_LABELS.get(name, name)),
                foreground="#e8eaf0",
            )
        self.tooltip.wm_geometry(f"+{event.x_root + 14}+{event.y_root + 14}")

    def _hide_tooltip(self, _event=None):
        if self.tooltip is not None:
            self.tooltip.destroy()
            self.tooltip = None
        self.friend_note_tooltip_key = None

    def _show_friend_notes(self, event):
        if self.friends_tree.identify_column(event.x) != "#1":
            self._hide_tooltip()
            return
        key = self.friends_tree.identify_row(event.y)
        record = self.friends.get(key)
        notes = (record or {}).get("notes", "").strip()
        if not record or not notes:
            self._hide_tooltip()
            return
        self.friend_note_tooltip_key = key
        if self.tooltip is None:
            self.tooltip = tk.Toplevel(self.root)
            self.tooltip.wm_overrideredirect(True)
            self.tooltip.wm_attributes("-topmost", True)
            self.tooltip_label = ttk.Label(
                self.tooltip, justify="left", wraplength=320, background="#1f2330",
                foreground="#e8eaf0", padding=(6, 4), borderwidth=1, relief="solid",
            )
            self.tooltip_label.pack()
        self.tooltip_label.configure(text=notes, foreground="#e8eaf0")
        self.tooltip.wm_geometry(f"+{event.x_root + 14}+{event.y_root + 14}")

    # ---------- friends ----------
    def reload_friends(self):
        if self.friend_store is None:
            return
        try:
            records = self.friend_store.list_identities()
        except sqlite3.Error as error:
            self.status_label.configure(text=f"Could not read friends: {error}")
            return
        self.friends = {
            record["creator_key"]: record for record in records
            if record["priority"] or record["blocked"]
        }
        self.blocked_keys = {key for key, record in self.friends.items() if record["blocked"]}
        self.friend_keys = {
            key for key, record in self.friends.items() if record["priority"] and not record["blocked"]
        }
        self.refresh_friends()

    def refresh_friends(self):
        def rank(item):
            key, record = item
            group = 2 if record["blocked"] else 0 if key in self.friend_seen else 1
            return group, str(record["handle"] or record["nickname"] or key).lower()

        existing = set(self.friends_tree.get_children())
        stale = existing - set(self.friends)
        if stale:
            self.friends_tree.delete(*stale)
        for index, (key, record) in enumerate(sorted(self.friends.items(), key=rank)):
            status = "blocked" if record["blocked"] else "online" if key in self.friend_seen else "offline"
            tags = (status,)
            if key in self.flash and status == "online":
                tags = ("flash_on" if self.flash[key] % 2 == 0 else "flash_off",)
            values = (record["handle"] or record["nickname"] or key, status.upper())
            if key in existing:
                self.friends_tree.item(key, values=values, tags=tags)
                self.friends_tree.move(key, "", index)
            else:
                self.friends_tree.insert("", index, iid=key, values=values, tags=tags)

    def _previously_watched_iid(self, source, identifier):
        prefix = "buzzcast-" if source == SOURCE_BUZZCAST else "tiktok-"
        return prefix + identifier

    def _remember_previously_watched(self, source, identifier, room):
        _key, _display, handle, nickname, creator_id = identity_from_stream(source, {}, room)
        display = f"@{handle}" if source == SOURCE_TIKTOK and handle else handle or nickname or "Unknown"
        opened_at = time.monotonic()
        key = (source, identifier)
        self.previously_watched[key] = {
            "creator_key": make_identity_key(source, handle, nickname, creator_id),
            "source": source,
            "handle": handle,
            "nickname": nickname,
            "creator_id": creator_id,
            "share_url": room.get("share_url"),
            "display": display,
            "opened_at": opened_at,
            "expires_at": opened_at + PREVIOUSLY_WATCHED_SECONDS,
        }
        self.refresh_previously_watched()

    def _expire_previously_watched(self):
        now = time.monotonic()
        expired = [
            key for key, record in self.previously_watched.items()
            if record["expires_at"] <= now
        ]
        for key in expired:
            del self.previously_watched[key]
        return bool(expired)

    def refresh_previously_watched(self):
        self._expire_previously_watched()
        existing = set(self.previously_watched_tree.get_children())
        entries = sorted(
            self.previously_watched.items(),
            key=lambda item: item[1]["opened_at"],
            reverse=True,
        )
        desired = {
            self._previously_watched_iid(source, identifier): record
            for (source, identifier), record in entries
        }
        for iid in existing - set(desired):
            self.previously_watched_tree.delete(iid)
        for index, (iid, record) in enumerate(desired.items()):
            if iid in existing:
                self.previously_watched_tree.item(iid, values=(record["display"],))
                self.previously_watched_tree.move(iid, "", index)
            else:
                self.previously_watched_tree.insert(
                    "", index, iid=iid, values=(record["display"],)
                )

    def show_previously_watched_menu(self, event):
        tree = self.previously_watched_tree
        iid = tree.identify_row(event.y)
        if not iid:
            return "break"
        record = next(
            (
                item for (source, identifier), item in self.previously_watched.items()
                if self._previously_watched_iid(source, identifier) == iid
            ),
            None,
        )
        if record is None:
            return "break"
        tree.selection_set(iid)
        menu = tk.Menu(self.root, tearoff=0)
        if record["creator_key"] in self.friend_keys:
            menu.add_command(label="Already a friend", state="disabled")
        else:
            menu.add_command(
                label="Add friend",
                command=lambda item=record: self._set_flags(
                    item["source"], item["handle"], item["nickname"], item["creator_id"],
                    friend=True, blocked=False, share_url=item["share_url"],
                ),
            )
        menu.tk_popup(event.x_root, event.y_root)
        return "break"

    def update_online(self, source):
        now = time.time()
        arrived, urls = [], {}
        for stream in self.state[source]["streams"]:
            room = stream_room(stream, source)
            key, display = identity_from_stream(source, stream, room)[:2]
            if key not in self.friend_keys:
                continue
            if key not in self.friend_seen:
                arrived.append((key, display))
            self.friend_seen[key] = now
            url = room.get("share_url")
            if url and url != self.friends[key]["share_url"]:
                urls[key] = url
                self.friends[key]["share_url"] = url
        for key, seen in list(self.friend_seen.items()):
            if key.startswith(f"{source}:") and now - seen > self.FRIEND_OFFLINE_GRACE_SECONDS:
                del self.friend_seen[key]
        if urls:
            try:
                self.friend_store.update_share_urls(urls)
            except sqlite3.Error as error:
                self.status_label.configure(text=f"Could not save friend link: {error}")
        for key, _display in arrived:
            self.flash[key] = FRIEND_FLASH_TICKS
        if arrived:
            self.hit_label.configure(text=f"FRIEND ONLINE: {', '.join(name for _, name in arrived)}")
            play_friend_sound()
            self._bell()
            if self.flash_timer is None:
                self.flash_timer = self.root.after(FRIEND_FLASH_INTERVAL_MS, self._flash_tick)
        self.refresh_friends()

    def _flash_tick(self):
        self.flash_timer = None
        self.flash = {key: left - 1 for key, left in self.flash.items() if left > 1}
        self.refresh_friends()
        if self.flash:
            self.flash_timer = self.root.after(FRIEND_FLASH_INTERVAL_MS, self._flash_tick)

    def _set_flags(self, source, handle, nickname, creator_id=None, **flags):
        if self.friend_store is None:
            return
        try:
            key = self.friend_store.set_flags(source, handle, nickname, creator_id, **flags)
        except sqlite3.Error as error:
            messagebox.showerror("LIVE Monitor", f"Could not save: {error}", parent=self.root)
            return
        # Someone added while already live shows online without a new alert.
        live = any(identity_from_stream(source, s)[0] == key for s in self.state[source]["streams"])
        if live:
            self.friend_seen[key] = time.time()
        self.reload_friends()
        self.request_render()

    # ---------- profile pictures (lazy: nothing fetches until a click) ----------
    def _ensure_picture_container(self):
        """Show the picture in a detachable Toplevel or docked in the main window."""
        detached = bool(self.picture_detached_var.get())
        if detached:
            if self.picture_window is None or not self.picture_window.winfo_exists():
                win = tk.Toplevel(self.root)
                win.title(self.picture_title)
                win.geometry(f"{AVATAR_DISPLAY_SIZE + 40}x{AVATAR_DISPLAY_SIZE + 80}")
                win.protocol("WM_DELETE_WINDOW", self._picture_window_closed)
                self.picture_window = win
                self.picture_window_label = ttk.Label(
                    win, text="Click a profile to see their picture.",
                    wraplength=AVATAR_DISPLAY_SIZE + 20,
                )
                self.picture_window_label.pack(fill="both", expand=True, padx=10, pady=10)
            else:
                self.picture_window.deiconify()
            self.picture_label = self.picture_window_label
            if self.picture_frame is not None:
                self.picture_frame.pack_forget()
        else:
            if self.picture_frame is None:
                self.picture_frame = ttk.Frame(self.root)
                self.picture_frame_label = ttk.Label(
                    self.picture_frame, text="Click a profile to see their picture.",
                    wraplength=470,
                )
                self.picture_frame_label.pack(fill="x")
            self.picture_frame.pack(side="bottom", fill="x", padx=10, pady=(0, 6))
            self.picture_label = self.picture_frame_label
            if self.picture_window is not None and self.picture_window.winfo_exists():
                self.picture_window.withdraw()
        self.picture_mode = "detached" if detached else "docked"

    def _picture_window_closed(self):
        # Closing the floating window docks it instead of losing it.
        self.picture_detached_var.set(False)
        self._set_picture_detached()

    def _set_picture_detached(self):
        self._ensure_picture_container()
        self._restore_picture()

    def _show_picture(self, photo):
        self.picture_label.configure(image=photo, text="")
        self.picture_label.image = photo

    def _set_picture_text(self, message):
        self.picture_label.configure(text=message, image="")
        self.picture_label.image = None

    def _restore_picture(self):
        key = self.avatar_selected_key
        if key is None or key not in self.avatar_cache:
            return
        photo = self.avatar_cache[key]
        if photo is None:
            self._set_picture_text("No picture available")
        else:
            self._show_picture(photo)

    def on_profile_click(self, event):
        iid = event.widget.identify_row(event.y)
        if iid:
            self.show_profile_picture(iid)

    def show_profile_picture(self, iid):
        """The ONLY place a picture is requested. Never called from render/refresh."""
        room = self.visible_rooms.get(iid)
        if room is None:
            return
        source = self.current_source
        key, display, _handle, _nickname, _creator_id = identity_from_stream(source, {}, room)
        self.avatar_selected_key = key
        self.picture_title = f"Profile picture - {display}"
        self._ensure_picture_container()
        if self.picture_window is not None and self.picture_window.winfo_exists():
            self.picture_window.title(self.picture_title)
        if key in self.avatar_cache:
            self._restore_picture()
            return
        if key in self.avatar_in_flight:
            self._set_picture_text(f"Loading picture for {display}...")
            return
        identifier = iid.split("-", 1)[1]
        stream = next(
            (item for item in self.state[source]["streams"]
             if room_identifier(stream_room(item, source), item) == identifier),
            None,
        )
        url = avatar_url(room) or avatar_url(stream)
        if not url:
            self.avatar_cache[key] = None
            self._set_picture_text(f"No picture in feed data for {display}")
            return
        self.avatar_in_flight.add(key)
        self._set_picture_text(f"Loading picture for {display}...")
        self._diag(f"{source}: fetching picture for {display}")
        self._background(
            lambda: fetch_avatar(url),
            lambda data, error: self._on_avatar(key, data, error),
        )

    def _on_avatar(self, key, data, error):
        """Runs on the UI thread via the ui_queue; keep the PhotoImage alive."""
        self.avatar_in_flight.discard(key)
        photo = None
        if error is None:
            try:
                photo = tk.PhotoImage(data=decode_avatar(data))
                factor = max(1, math.ceil(max(photo.width(), photo.height()) / AVATAR_DISPLAY_SIZE))
                if factor > 1:
                    photo = photo.subsample(factor, factor)
            except Exception as failure:
                error = str(failure)
                photo = None
        self.avatar_cache[key] = photo
        if self.avatar_selected_key != key:
            return
        if error:
            self._set_picture_text(f"Could not load picture: {str(error)[:120]}")
        elif photo is None:
            self._set_picture_text("Could not load picture")
        else:
            self._show_picture(photo)

    def show_identity_menu(self, event):
        tree = event.widget
        iid = tree.identify_row(event.y)
        room = self.visible_rooms.get(iid)
        if room is None:
            return
        tree.selection_set(iid)
        source = self.current_source
        key, _display, handle, nickname, creator_id = identity_from_stream(source, {}, room)
        who = (source, handle, nickname, creator_id)
        url = room.get("share_url")
        menu = tk.Menu(self.root, tearoff=0)
        if key in self.friend_keys:
            menu.add_command(label="Remove friend", command=lambda: self._set_flags(*who, friend=False))
            menu.add_command(label="Edit friend notes", command=lambda: self.edit_friend_notes(key))
        else:
            menu.add_command(
                label="Add friend",
                command=lambda: self._set_flags(*who, friend=True, blocked=False, share_url=url),
            )
        menu.add_command(label="Block", command=lambda: self._set_flags(*who, blocked=True))
        menu.add_command(label="Show profile picture", command=lambda: self.show_profile_picture(iid))
        menu.add_separator()
        menu.add_command(
            label="Open in new window",
            command=lambda: self._open_room_and_demote(source, iid.split("-", 1)[1], room),
        )
        menu.tk_popup(event.x_root, event.y_root)
        return "break"

    def show_friend_menu(self, event):
        key = self.friends_tree.identify_row(event.y)
        record = self.friends.get(key)
        if not record:
            return
        self.friends_tree.selection_set(key)
        who = (record["source"], record["handle"], record["nickname"], key.split(":", 1)[1])
        friend, blocked = bool(record["priority"]), bool(record["blocked"])
        menu = tk.Menu(self.root, tearoff=0)
        menu.add_command(label="Open", command=self.open_friend_stream)
        menu.add_command(label="Edit notes", command=lambda: self.edit_friend_notes(key))
        menu.add_command(
            label="Unfriend" if friend else "Add friend",
            command=lambda: self._set_flags(*who, friend=not friend, blocked=None if friend else False),
        )
        menu.add_command(
            label="Unblock" if blocked else "Block",
            command=lambda: self._set_flags(*who, blocked=not blocked),
        )
        menu.add_separator()
        menu.add_command(label="Remove from list", command=lambda: self.remove_friend(key))
        menu.tk_popup(event.x_root, event.y_root)
        return "break"

    def edit_friend_notes(self, key):
        record = self.friends.get(key)
        if not record or self.friend_store is None:
            return
        name = record["handle"] or record["nickname"] or key
        window = tk.Toplevel(self.root)
        window.title(f"Notes for {name}")
        window.transient(self.root)
        window.geometry("460x340")
        window.minsize(380, 260)
        window.attributes("-topmost", bool(self.topmost_var.get()))
        window.lift()
        window.grab_set()

        ttk.Label(window, text="Write your note below. Save with the button or Ctrl+Enter.").pack(
            anchor="w", padx=8, pady=(8, 0)
        )
        text = tk.Text(window, wrap="word", undo=True)
        text.pack(fill="both", expand=True, padx=8, pady=(6, 8))
        text.insert("1.0", record.get("notes", ""))
        buttons = ttk.Frame(window)
        buttons.pack(fill="x", padx=8, pady=(0, 8))

        def save():
            note = text.get("1.0", "end-1c")
            try:
                self.friend_store.set_notes(key, note)
            except sqlite3.Error as error:
                messagebox.showerror("LIVE Monitor", f"Could not save notes: {error}", parent=window)
                return
            record["notes"] = note
            self._hide_tooltip()
            window.destroy()

        def save_shortcut(_event=None):
            save()
            return "break"

        ttk.Button(buttons, text="Save notes", command=save).pack(side="right")
        ttk.Button(buttons, text="Cancel", command=window.destroy).pack(side="right", padx=(0, 6))
        window.bind("<Escape>", lambda _event: window.destroy())
        window.bind("<Control-Return>", save_shortcut)
        window.bind("<Control-s>", save_shortcut)
        window.protocol("WM_DELETE_WINDOW", save)
        text.focus_set()

    def remove_friend(self, key):
        try:
            self.friend_store.delete(key)
        except sqlite3.Error as error:
            messagebox.showerror("LIVE Monitor", f"Could not remove: {error}", parent=self.root)
            return
        self.friend_seen.pop(key, None)
        self.reload_friends()
        self.request_render()

    # ---------- opening streams ----------
    def open_selected_stream(self, event):
        room = self.visible_rooms.get(event.widget.identify_row(event.y))
        if room is not None:
            self.open_room(room)

    def open_friend_stream(self, _event=None):
        selected = self.friends_tree.selection()
        record = self.friends.get(selected[0]) if selected else None
        if not record:
            return
        room = {
            "share_url": record["share_url"],
            "owner": {"display_id": record["handle"], "nickname": record["nickname"]},
        }
        if record["source"] == SOURCE_BUZZCAST:
            room["_source"] = SOURCE_BUZZCAST
        self.open_room(room)

    def open_room(self, room, new_window=False):
        try:
            if room.get("_source") == SOURCE_BUZZCAST:
                url = room.get("share_url")
            else:
                url = live_url((room.get("owner") or {}).get("display_id"))
            open_url_in_existing_chrome(url, new_window=new_window)
        except (OSError, RuntimeError, ValueError) as error:
            self.notice_until = time.monotonic() + 5
            self.status_label.configure(text=str(error))
            return False
        self.notice_until = time.monotonic() + 5
        self.status_label.configure(text=f"Opened LIVE in a {'new window' if new_window else 'new tab'}.")
        return True

    def _open_room_and_demote(self, source, identifier, room):
        if not self.open_room(room, new_window=True):
            return
        self.opened_stream_demotions[(source, identifier)] = (
            time.monotonic() + OPENED_STREAM_DEMOTION_SECONDS
        )
        self._remember_previously_watched(source, identifier, room)
        self.request_render()

    # ---------- alert history ----------
    def show_alert_history(self):
        if self.history_window is not None and self.history_window.winfo_exists():
            self.history_window.lift()
            self.refresh_alert_history()
            return
        window = tk.Toplevel(self.root)
        window.title("Alert history")
        window.geometry("860x520")
        window.attributes("-topmost", bool(self.topmost_var.get()))
        self.history_window = window
        columns = ("time", "source", "creator", "type", "confidence", "state", "reason", "outcome")
        self.alert_tree = ttk.Treeview(window, columns=columns, show="headings", selectmode="browse")
        for name, width in zip(columns, (70, 100, 110, 90, 90, 70, 230, 90)):
            self.alert_tree.heading(name, text=name.upper())
            self.alert_tree.column(name, width=width, anchor="w")
        self.alert_tree.pack(fill="both", expand=True)
        self.alert_tree.bind("<Double-1>", lambda _event: self.act_on_alert("opened"))
        buttons = ttk.Frame(window, padding=6)
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Open", command=lambda: self.act_on_alert("opened")).pack(side="left")
        ttk.Button(buttons, text="Dismiss", command=lambda: self.act_on_alert("dismissed")).pack(side="left")
        self.evaluation_label = ttk.Label(window, wraplength=840, padding=6)
        self.evaluation_label.pack(fill="x")
        self.refresh_alert_history()

    def refresh_alert_history(self):
        if self.alerts_loading:
            return
        self.alerts_loading = True

        def load():
            alerts, summaries = [], []
            for source, store in self.histories.items():
                if store:
                    alerts.extend(store.alert_history())
                    summaries.append(f"{source}\n{store.evaluation_summary()}")
            alerts.sort(key=lambda alert: alert["created_at"], reverse=True)
            return alerts, "\n".join(summaries)

        self._background(load, self._show_alerts)

    def _show_alerts(self, result, error):
        self.alerts_loading = False
        if self.history_window is None or not self.history_window.winfo_exists():
            return
        if error:
            self.evaluation_label.configure(text=f"Could not read alert history: {error}")
            return
        alerts, summary = result
        selected = self.alert_tree.selection()
        position = self.alert_tree.yview()[0]
        self.alert_tree.delete(*self.alert_tree.get_children())
        self.alert_records = {}
        for alert in alerts:
            iid = f"{alert['source']}:{alert['id']}"
            future = json.loads(alert["outcome_json"] or "{}").get("observed_future_peak")
            self.alert_records[iid] = alert
            self.alert_tree.insert("", "end", iid=iid, values=(
                datetime.fromtimestamp(alert["created_at"]).strftime("%H:%M:%S"),
                alert["source"], alert["handle"] or alert["nickname"] or "LIVE",
                alert["alert_type"], alert["confidence"], alert["state"], alert["reason"],
                "unknown" if future is None else f"peak {future:,}",
            ))
        kept = [item for item in selected if item in self.alert_records]
        if kept:
            self.alert_tree.selection_set(kept)
        self.alert_tree.yview_moveto(position)
        self.evaluation_label.configure(text=summary)

    def act_on_alert(self, action):
        selected = self.alert_tree.selection()
        if not selected:
            return
        alert = self.alert_records[selected[0]]
        if action == "opened" and not self.open_room(json.loads(alert["room_json"])):
            return
        store = self.histories[alert["source"]]
        self._background(
            lambda: store.set_alert_state(alert["id"], action),
            lambda _result, _error: self.refresh_alert_history(),
        )

    # ---------- stats ----------
    def show_stats_window(self):
        if self.stats_window is not None and self.stats_window.winfo_exists():
            self.stats_window.lift()
            self.refresh_stats_window()
            return
        window = tk.Toplevel(self.root)
        window.title("Stats Leaderboard")
        window.geometry("1100x640")
        window.attributes("-topmost", bool(self.topmost_var.get()))
        self.stats_window = window
        row = ttk.Frame(window, padding=8)
        row.pack(fill="x")
        self.stats_source_var = tk.StringVar(value="All")
        self.stats_bracket_var = tk.StringVar(value="Absolute")
        for label, variable, values in (
            ("Source", self.stats_source_var, ("All",) + SOURCES),
            ("Bracket", self.stats_bracket_var, STATS_BRACKETS),
        ):
            ttk.Label(row, text=label).pack(side="left")
            combo = ttk.Combobox(row, textvariable=variable, values=values, state="readonly", width=16)
            combo.pack(side="left", padx=(6, 16))
            combo.bind("<<ComboboxSelected>>", lambda _event: self.refresh_stats_window())
        ttk.Button(row, text="Refresh", command=self.refresh_stats_window).pack(side="right")
        table = ttk.Frame(window, padding=(8, 0))
        table.pack(fill="both", expand=True)
        self.stats_tree = ttk.Treeview(
            table, columns=[column[0] for column in self.STATS_COLUMNS],
            show="headings", selectmode="browse",
        )
        for key, heading, width, numeric in self.STATS_COLUMNS:
            self.stats_tree.heading(key, text=heading, command=lambda k=key: self._stats_sort(k))
            self.stats_tree.column(
                key, width=width, minwidth=40, anchor="e" if numeric else "w", stretch=key == "identity"
            )
        for tag, colour in (("top", "#ff718a"), ("high", "#ffc857"), ("hit", "#53c8ff")):
            self.stats_tree.tag_configure(tag, foreground=colour)
        scroll = ttk.Scrollbar(table, orient="vertical", command=self.stats_tree.yview)
        self.stats_tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.stats_tree.pack(side="left", fill="both", expand=True)
        self.stats_summary_label = ttk.Label(window, wraplength=1080, padding=8)
        self.stats_summary_label.pack(fill="x")
        self.refresh_stats_window()

    def refresh_stats_window(self):
        if self.stats_loading:
            return
        self.stats_loading = True
        chosen = self.stats_source_var.get()
        bracket = self.stats_bracket_var.get()

        def load():
            rows = []
            for source, store in self.histories.items():
                if store and chosen in ("All", source):
                    rows.extend(store.leaderboard_stats(source=source, bracket=bracket))
            return rows

        self.stats_summary_label.configure(text="Loading…")
        self._background(load, self._stats_loaded)

    def _stats_loaded(self, rows, error):
        self.stats_loading = False
        if self.stats_window is None or not self.stats_window.winfo_exists():
            return
        if error:
            self.stats_summary_label.configure(text=f"Could not read stats: {error}")
            return
        self.stats_records = rows
        self._show_stats()

    def _stats_sort(self, key):
        if self.stats_sort_key == key:
            self.stats_sort_reverse = not self.stats_sort_reverse
        else:
            numeric = {column[0] for column in self.STATS_COLUMNS if column[3]}
            self.stats_sort_key = key
            self.stats_sort_reverse = key in numeric
        self._show_stats()

    def _stats_value(self, row, key):
        value = row.get(key)
        if key == "milestones":
            return ",".join(str(mark) for mark in value or []) or "—"
        if value is None:
            return "—"
        if key in ("age_at_peak", "duration", "max_interval"):
            return f"{value / 60:.1f}m"
        if key in ("peak_vpm", "trend_vpm", "accel"):
            return f"{value:+,.0f}"
        if key == "peak":
            return f"{value:,}"
        return str(value)

    def _show_stats(self):
        key = self.stats_sort_key
        present = [row for row in self.stats_records if row.get(key) is not None]
        missing = [row for row in self.stats_records if row.get(key) is None]
        present.sort(key=lambda row: row[key], reverse=self.stats_sort_reverse)
        rows = present + missing
        self.stats_tree.delete(*self.stats_tree.get_children())
        for index, row in enumerate(rows, start=1):
            row["rank"] = index
            band = viewer_band(row["peak"])
            self.stats_tree.insert(
                "", "end", iid=f"{row['source']}:{row['session_id']}",
                values=tuple(self._stats_value(row, column[0]) for column in self.STATS_COLUMNS),
                tags=(band,) if band != "quiet" else (),
            )
        summary = f"{len(rows)} sessions"
        if rows:
            peaks = [row["peak"] for row in rows]
            summary += f" · top peak {max(peaks):,} · median peak {int(statistics.median(peaks)):,}"
        self.stats_summary_label.configure(text=summary)

    # ---------- settings, timers, shutdown ----------
    def maximum_followers(self):
        try:
            return max(0, int(self.max_followers_var.get() or "0"))
        except ValueError:
            return 0

    def purge_down_threshold(self):
        try:
            return max(0, int(self.purge_var.get() or "0"))
        except ValueError:
            return 0

    def max_pages(self):
        try:
            return max(0, min(1000, int(self.pages_var.get().strip())))
        except ValueError:
            return int(MAX_PAGES)

    def refresh_seconds(self):
        try:
            seconds = int(self.refresh_seconds_var.get().strip())
        except ValueError:
            return DEFAULT_REFRESH_SECONDS
        return max(MIN_REFRESH_SECONDS, min(86400, seconds))

    def _normalize_pages(self):
        self.pages_var.set(str(self.max_pages()))

    def _normalize_refresh(self):
        self.refresh_seconds_var.set(str(self.refresh_seconds()))
        self.reschedule_all()

    def update_stats_line(self):
        parts = []
        for source in SOURCES:
            state = self.state[source]
            name = source.split()[0]
            if state["last_success_at"] is None:
                text = f"{name}: waiting"
            else:
                age = time.time() - state["last_success_at"]
                text = f"{name}: {age:.0f}s ago, {state['collected']:,} sessions"
            if state["error"]:
                text += f" · PULL FAILED: {state['error'][:80]}"
            if self.history_errors.get(source):
                text += f" · HISTORY ERROR: {self.history_errors[source][:80]}"
            r2_errors = [value for value in self.r2_errors[source].values() if value]
            if r2_errors:
                text += f" · R2 ERROR: {'; '.join(r2_errors)[:80]}"
            parts.append(text)
        if SOUNDS.last_error:
            parts.append(SOUNDS.last_error)
        self.stats_label.configure(text="\n".join(parts))

    def _tick(self):
        if self.closed:
            return
        self.root.after(1000, self._tick)
        if self._expire_opened_stream_demotions():
            self.request_render()
        if self._expire_previously_watched():
            self.refresh_previously_watched()
        self.update_stats_line()
        for iid, room in self.visible_rooms.items():
            if self.tree.exists(iid):
                self.tree.set(iid, "duration", duration_text(room.get("start_time")))

    def close(self):
        self.closed = True
        for source in SOURCES:
            self._cancel_scheduled(source)
        if self.picture_window is not None and self.picture_window.winfo_exists():
            self.picture_window.destroy()
        client = self.backend or self.connecting
        if client:
            client.close()
        self.root.destroy()


def main():
    root = tk.Tk()
    DesktopMonitor(root)
    root.mainloop()


if __name__ == "__main__":
    main()
