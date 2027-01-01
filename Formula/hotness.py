import json
import numpy as np

QUANTILES = (0.5, 0.9, 0.99)


def design(viewers, age_s, params):
    """Smooth surface: cubic in size, quadratic in age, with interactions."""
    size = np.log10(np.maximum(viewers, 1))
    age = np.log10(np.maximum(age_s / 60, 0.25))
    size = np.clip(size, *params["size_range"])
    age = np.clip(age, *params["age_range"])
    u = (size - params["size_mean"]) / params["size_sd"]
    v = (age - params["age_mean"]) / params["age_sd"]
    return np.column_stack([u ** i * v ** j for i in range(4) for j in range(3)])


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