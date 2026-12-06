"""Reproducible exact and numerical tails for fixed-cardinality volume sampling.

Run from the repository root with the development dependencies installed.
"""
from fractions import Fraction
from itertools import combinations
import json
import math

import numpy as np


def one_row_obstruction():
    cases = []
    for parameter in (3, 7, 15, 31, 63):
        column = Fraction(2 * parameter, 1 + parameter**2)
        complement = Fraction(parameter**2 - 1, 1 + parameter**2)
        assert column < complement and column**2 + complement**2 == 1
        cases.append(
            {
                "singular_value_cutoff_inclusive": str(column),
                "failure_mass": str(column**2),
            }
        )
    return cases


def empirical_tails(seed=20261206, repetitions=20000):
    rng = np.random.default_rng(seed)
    k, n = 4, 14
    frame = np.linalg.qr(rng.standard_normal((n, k)))[0].T
    subsets = list(combinations(range(n), k))
    blocks = np.moveaxis(frame[:, subsets], 0, 1)
    values = np.linalg.svd(blocks, compute_uv=False)
    least = values[:, -1]
    weights = np.prod(values, axis=1) ** 2
    assert math.isclose(float(weights.sum()), 1.0, abs_tol=1e-12)
    weights /= weights.sum()
    samples = rng.choice(least.size, size=(repetitions, 8), p=weights)

    rows = []
    for draws in (1, 2, 4, 8):
        best = np.max(least[samples[:, :draws]], axis=1)
        points = []
        for threshold in (0.04, 0.06, 0.09, 0.135, 0.20, 0.30):
            count = int(np.count_nonzero(best < threshold))
            enumerated_mass = float(weights[least < threshold].sum())
            points.append(
                {
                    "threshold": threshold,
                    "failure_count": count,
                    "failure_frequency": count / repetitions,
                    "enumerated_failure_mass": enumerated_mass**draws,
                }
            )
        fit_points = [p for p in points if 20 <= p["failure_count"] <= repetitions // 2]
        exponent = None
        if len(fit_points) >= 2:
            exponent = float(np.polyfit(
                np.log([p["threshold"] for p in fit_points]),
                np.log([p["failure_frequency"] for p in fit_points]),
                1,
            )[0])
        rows.append({
            "independent_draws": draws,
            "points": points,
            "fit_point_count": len(fit_points),
            "empirical_exponent": exponent,
        })
    return {
        "claim": "NUMERICALLY OBSERVED",
        "law": "Independent square volume draws, retaining the largest smallest singular value",
        "frame": "Transpose of the thin QR factor of a seeded standard-normal matrix",
        "shape": [k, n],
        "seed": seed,
        "repetitions": repetitions,
        "numpy": np.__version__,
        "fit_rule": "Fit log frequency against log threshold using counts from 20 to repetitions/2",
        "samples": rows,
    }


if __name__ == "__main__":
    print(json.dumps(
        {"exact_one_row": one_row_obstruction(), "empirical": empirical_tails()},
        indent=2,
    ))
