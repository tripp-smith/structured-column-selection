"""Exact rational checks for the approximate-frame expectation.

Run as `python -m experiments.approx_frame_sanity` from the repository root.
"""
from fractions import Fraction
from itertools import combinations
from math import prod

from structselect.volume_exact import _ldl, _trace_from_factor


def gram(rows, subset):
    return [[sum(a[j] * b[j] for j in subset) for b in rows] for a in rows]


def expectation(rows):
    k, n = len(rows), len(rows[0])
    full_factor = _ldl(gram(rows, range(n)))
    if full_factor is None:
        raise ValueError("expected full row rank")
    determinant = prod(full_factor[1])
    trace = _trace_from_factor(*full_factor)
    weighted, mass = Fraction(), Fraction()
    for subset in combinations(range(n), k):
        local = _ldl(gram(rows, subset))
        if local is None:
            continue
        probability = prod(local[1]) / determinant
        mass += probability
        weighted += probability * _trace_from_factor(*local)
    assert mass == 1
    return weighted, (n - k + 1) * trace


def main():
    exact = [[Fraction(3, 5), Fraction(4, 5)]]
    scale = Fraction(11, 10)
    scaled = [[scale * entry for entry in exact[0]]]
    singular_support = [[Fraction(1), Fraction(0)]]
    all_cases = [expectation(rows) for rows in (exact, scaled, singular_support)]
    assert all_cases == [(2, 2), (Fraction(200, 121), Fraction(200, 121)), (1, 2)]
    epsilon = abs(scale**2 - 1)
    assert abs(all_cases[1][0] - 2) <= 2 * epsilon / (1 - epsilon)
    for label, (actual, reference) in zip(("exact", "scaled", "singular_support"), all_cases):
        print(label, "actual", actual, "reference", reference)


if __name__ == "__main__":
    main()
