import os
import sqlite3
from bisect import bisect_right
from itertools import groupby
from pathlib import Path

WINDOW = 60        # measure arrivals over at least this many seconds
MAX_WINDOW = 180   # reject windows stretched by gaps in collection

local = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
source_path = Path(local) / "gotiktoklive" / "desktop" / "history.sqlite3"
source = sqlite3.connect(source_path.as_uri() + "?mode=ro", uri=True)

out = sqlite3.connect("model.sqlite3")
out.execute("DROP TABLE IF EXISTS growth")
out.execute("""
    CREATE TABLE growth (
        observation_id INTEGER PRIMARY KEY,
        session_id TEXT, observed_at REAL, age_s REAL, viewers INTEGER,
        prev_seconds REAL, prev_new INTEGER,
        start_viewers INTEGER, start_age_s REAL,
        window_s REAL, window_new INTEGER, rate_per_min REAL
    )""")

query = source.execute("""
    SELECT session_id, observed_at, observation_id, age, viewers
    FROM features
    WHERE source = 'BuzzCast Latest' AND viewers IS NOT NULL AND age IS NOT NULL
    ORDER BY session_id, observed_at""")

total = usable = decreases = 0
for session_id, group in groupby(query, key=lambda row: row[0]):
    rows = list(group)
    times = [row[1] for row in rows]
    records = []
    for i, (_, now, obs_id, age, viewers) in enumerate(rows):
        prev_seconds = prev_new = None
        if i > 0:
            prev_seconds = now - rows[i - 1][1]
            prev_new = viewers - rows[i - 1][4]
            decreases += prev_new < 0

        start_viewers = start_age = span = new = rate = None
        j = bisect_right(times, now - WINDOW) - 1
        if j >= 0 and now - times[j] <= MAX_WINDOW:
            span = now - times[j]
            start_viewers = rows[j][4]
            start_age = rows[j][3]
            new = viewers - start_viewers
            if new >= 0:
                rate = new * 60 / span
                usable += 1

        records.append((obs_id, session_id, now, age, viewers, prev_seconds, prev_new,
                        start_viewers, start_age, span, new, rate))
    out.executemany("INSERT INTO growth VALUES (?,?,?,?,?,?,?,?,?,?,?,?)", records)
    total += len(records)

out.commit()
print(f"rows written: {total:,}")
print(f"rows with a usable 60s rate: {usable:,}")
print(f"times the viewer count went DOWN: {decreases:,}")