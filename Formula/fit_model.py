import json
import sqlite3
import sys
import numpy as np
import matplotlib.pyplot as plt
import hotness

CHUNK = 200_000
# Default keeps the original 0.5-99.5% clipping so the baseline printout is comparable.
# --full-range fits on every row, including the top 0.5% of viewers and age.
FULL_RANGE = "--full-range" in sys.argv[1:]
TOP_PERCENTILE = 100.0 if FULL_RANGE else 99.5

con = sqlite3.connect("model.sqlite3")
rows = con.execute("""
    SELECT session_id, observed_at, start_viewers, start_age_s, rate_per_min
    FROM growth
    WHERE rate_per_min IS NOT NULL AND start_viewers >= 1
    ORDER BY observed_at""").fetchall()

codes = {}
session = np.array([codes.setdefault(r[0], len(codes)) for r in rows])
viewers = np.array([r[2] for r in rows], float)
age = np.array([r[3] for r in rows], float)
rate = np.array([r[4] for r in rows], float)
y = np.log1p(rate)
size_log = np.log10(viewers)
age_log = np.log10(np.maximum(age / 60, 0.25))

# Every row is used. A stream's repeated rows in one size range share one vote,
# so long-running streams do not dominate.
size_cell = np.floor(size_log * 8).astype(int)
_, inverse, counts = np.unique(session * 1000 + size_cell,
                               return_inverse=True, return_counts=True)
weight = 1.0 / counts[inverse]


def fit(mask):
    params = {
        "size_range": np.percentile(size_log[mask], [0.5, TOP_PERCENTILE]).tolist(),
        "age_range": np.percentile(age_log[mask], [0.5, TOP_PERCENTILE]).tolist(),
        "size_mean": float(size_log[mask].mean()), "size_sd": float(size_log[mask].std()),
        "age_mean": float(age_log[mask].mean()), "age_sd": float(age_log[mask].std()),
        "coefficients": {},
    }
    index = np.flatnonzero(mask)
    beta = np.zeros(hotness.N)
    for q in hotness.QUANTILES:
        for iteration in range(300):
            A = np.eye(hotness.N) * 1e-8 + hotness.smoothing()
            b = np.zeros(hotness.N)
            for start in range(0, len(index), CHUNK):
                part = index[start:start + CHUNK]
                X = hotness.design(viewers[part], age[part], params)
                w = weight[part] / (2 * (np.abs(y[part] - X @ beta) + 1e-4))
                A += X.T @ (X * w[:, None])
                b += X.T @ (w * y[part] + weight[part] * (q - 0.5))
            new_beta = np.linalg.solve(A, b)
            change = np.max(np.abs(new_beta - beta))
            beta = new_beta
            if change < 1e-5:
                break
        print(f"  quantile {q}: {iteration + 1} iterations, last change {change:.1e}")
        params["coefficients"][str(q)] = beta.tolist()
    return params


# Test honestly: fit on the earlier 70% of streams, check on the later 30%
train = session < int(len(codes) * 0.7)
print(f"mode: {'full range (top 0.5% included)' if FULL_RANGE else 'baseline (top 0.5% clipped)'}")
print(f"{len(rows):,} rows, {len(codes):,} streams, {np.mean(rate == 0):.0%} of rows had no arrivals")
print("fitting on earlier streams")
model = fit(train)

test = ~train
predicted = hotness.lines(viewers[test], age[test], model)
above_hot = y[test] > predicted[:, 1]
above_top = y[test] > predicted[:, 2]
old_clip = (viewers >= 470) | (age / 60 >= 15)
tail = old_clip[test]
print(f"\nRows above the old clip (470 viewers or 15 min): {old_clip.sum():,} of {len(rows):,} "
      f"({old_clip.mean():.1%}); in later streams: {tail.sum():,} of {test.sum():,}")
print("\nLater streams above each line (targets: 10% and 1%)")
size_bands = [1, 30, 100, 300, 1000, 3000, np.inf]
age_bands = [0, 2, 5, 15, 60, np.inf]
for a_lo, a_hi in zip(age_bands, age_bands[1:]):
    for s_lo, s_hi in zip(size_bands, size_bands[1:]):
        cell = ((viewers[test] >= s_lo) & (viewers[test] < s_hi) &
                (age[test] / 60 >= a_lo) & (age[test] / 60 < a_hi))
        if cell.sum() >= 200:
            w = weight[test][cell]
            print(f"  age {a_lo}-{a_hi}m, {s_lo}-{s_hi} viewers, {cell.sum():,} rows: "
                  f"{np.average(above_hot[cell], weights=w):.1%}  "
                  f"{np.average(above_top[cell], weights=w):.1%}")

for label, cell in (("above 470 viewers", viewers[test] >= 470),
                    ("above 15 min", age[test] / 60 >= 15),
                    ("above 470 viewers OR 15 min", tail),
                    ("above 1000 viewers", viewers[test] >= 1000)):
    if cell.sum() >= 50:
        w = weight[test][cell]
        print(f"  tail {label}, {cell.sum():,} rows: "
              f"{np.average(above_hot[cell], weights=w):.1%}  "
              f"{np.average(above_top[cell], weights=w):.1%}")

print("\nfitting on everything")
final = fit(np.ones(len(rows), bool))
print(f"final clip: {10 ** final['size_range'][1]:.0f} viewers, "
      f"{10 ** final['age_range'][1]:.1f} min")
suffix = "_full" if FULL_RANGE else ""
with open(f"model{suffix}.json", "w") as handle:
    json.dump(final, handle, indent=2)


def weighted_quantile(values, weights, q):
    order = np.argsort(values)
    total = np.cumsum(weights[order])
    return values[order][np.searchsorted(total, q * total[-1])]


# Dots are the real data, lines are the formula
fig, axes = plt.subplots(1, 3, figsize=(18, 6), sharey=True)
edges = 10 ** np.arange(0, 5.01, 0.2)
for ax, q, title in zip(axes, hotness.QUANTILES, ("typical", "hot", "exploding")):
    for colour, a_lo, a_hi in zip(("red", "orange", "green", "blue", "purple"),
                                  age_bands, age_bands[1:]):
        band = (age / 60 >= a_lo) & (age / 60 < a_hi)
        xs, dots, ages = [], [], []
        for s_lo, s_hi in zip(edges, edges[1:]):
            cell = band & (viewers >= s_lo) & (viewers < s_hi)
            if cell.sum() >= 200:
                xs.append(np.median(viewers[cell]))
                ages.append(np.median(age[cell]))
                dots.append(weighted_quantile(y[cell], weight[cell], q))
        if xs:
            xs = np.array(xs)
            typical_age = np.array(ages)
            curve = hotness.lines(xs, typical_age, final)[:, hotness.QUANTILES.index(q)]
            ax.scatter(xs, dots, color=colour, s=15)
            ax.plot(xs, curve, color=colour, label=f"{a_lo}-{a_hi} min")
    ax.set_xscale("log")
    ax.set_title(title)
    ax.set_xlabel("total viewers")
ticks = [0, 1, 5, 20, 100, 500, 2000]
axes[0].set_yticks(np.log1p(ticks), [str(t) for t in ticks])
axes[0].set_ylabel("new viewers per minute")
axes[0].legend()
plt.tight_layout()
plt.savefig(f"model{suffix}.png", dpi=150)
plt.show()