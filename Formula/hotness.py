import json
import numpy as np

QUANTILES = (0.5, 0.9, 0.99)


SIZE_KNOTS = np.linspace(0, 4, 9)    # log10 viewers: 1 to 10,000
AGE_KNOTS = np.array([-0.6, -0.3, 0.0, 0.3, 0.6, 0.9, 1.2, 1.5, 1.8])   # log10 minutes
N = len(SIZE_KNOTS) * len(AGE_KNOTS)


def hats(values, knots):
    return np.column_stack([np.interp(values, knots, row) for row in np.eye(len(knots))])


def design(viewers, age_s, params):
    size = hats(np.log10(np.maximum(viewers, 1)), SIZE_KNOTS)
    age = hats(np.log10(np.maximum(age_s / 60, 0.25)), AGE_KNOTS)
    return (size[:, :, None] * age[:, None, :]).reshape(len(size), N)


def smoothing(strength=1.0):
    """Stops the surface wiggling, and fills in areas with little data."""
    ns, na = len(SIZE_KNOTS), len(AGE_KNOTS)
    a = np.kron(np.diff(np.eye(ns), 2, axis=0), np.eye(na))
    b = np.kron(np.eye(ns), np.diff(np.eye(na), 2, axis=0))
    return strength * (a.T @ a + b.T @ b)


def lines(viewers, age_s, model):
    """Typical, hot and exploding arrivals per minute, on the log scale."""
    X = design(np.atleast_1d(viewers), np.atleast_1d(age_s), model)
    predicted = np.column_stack([X @ np.array(model["coefficients"][str(q)])
                                 for q in QUANTILES])
    return np.maximum.accumulate(predicted, axis=1)   # lines may not cross


def score(viewers_before, rate_per_min, age_s, model_file="model.json"):
    """0 = typical, 1 = top 10% for this size and age."""
    with open(model_file) as handle:
        model = json.load(handle)
    q = lines(viewers_before, age_s, model)
    spread = np.maximum(q[:, 1] - q[:, 0], 0.1)
    return (np.log1p(np.atleast_1d(rate_per_min)) - q[:, 0]) / spread