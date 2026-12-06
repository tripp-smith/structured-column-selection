"""Exact checks of the stopped volume law and refinement obstructions."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


def one_row_stopped_law(frame, target):
    """Enumerate the reverse-deletion law using exact determinant ratios."""
    n = len(frame)
    mass = {tuple(range(n)): Fraction(1)}
    energy = [a * a for a in frame]
    for size in range(n, target, -1):
        next_mass = defaultdict(Fraction)
        for panel, parent_mass in mass.items():
            volume = sum(energy[j] for j in panel)
            for j in panel:
                child_volume = volume - energy[j]
                if child_volume:
                    child = tuple(i for i in panel if i != j)
                    next_mass[child] += parent_mass * child_volume / ((size - 1) * volume)
        mass = next_mass
    closed_form = {
        subset: sum(energy[j] for j in subset) / comb(n - 1, target - 1)
        for subset in combinations(range(n), target)
    }
    assert all(mass.get(subset, 0) == weight for subset, weight in closed_form.items())
    assert sum(mass.values()) == 1
    return dict(mass)


def least_squares(frame, response):
    return sum(a * y for a, y in zip(frame, response))


def residual(frame, response, estimate):
    return sum((a * estimate - y) ** 2 for a, y in zip(frame, response))


def max_volume_one_row(frame):
    return max(range(len(frame)), key=lambda j: abs(frame[j]))


def main():
    frame = [Fraction(3, 5), Fraction(4, 5), Fraction()]
    assert sum(a * a for a in frame) == 1
    for target in range(1, len(frame) + 1):
        one_row_stopped_law(frame, target)
    response = [1, 0, 0]
    pivot = max_volume_one_row(frame)
    estimate = response[pivot] / frame[pivot]
    optimum = least_squares(frame, response)
    assert (estimate, optimum) == (0, Fraction(3, 5))

    # A unique maximum-volume pivot whose squared coefficient is below 1/2.
    frame = [Fraction(3, 5), Fraction(16, 25), Fraction(12, 25)]
    assert sum(a * a for a in frame) == 1
    pivot = max_volume_one_row(frame)
    response = [int(i == pivot) - frame[pivot] * a for i, a in enumerate(frame)]
    refined = response[pivot] / frame[pivot]
    best = least_squares(frame, response)
    ratio = residual(frame, response, refined) / residual(frame, response, best)
    assert ratio == Fraction(625, 256) > 2
    print("Exact stopped law verified on three panel sizes.")
    print("Refined and full least-squares estimates", estimate, optimum)
    print("Refined residual divided by optimal residual", ratio)


if __name__ == "__main__":
    main()
