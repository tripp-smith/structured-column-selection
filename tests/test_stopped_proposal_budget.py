"""Exact finite check of the coupling between the budget and the endpoint."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def test_stopped_proposal_budget_scales_each_endpoint():
    # Rank-one Parseval frame, including zero-volume panels.
    squared_columns = (Fraction(9, 25), Fraction(16, 25), Fraction(0), Fraction(0))
    full = frozenset(range(len(squared_columns)))

    def volume(panel):
        return sum(squared_columns[j] for j in panel)

    for target in range(1, len(full) + 1):
        widths = range(len(full), target, -1)
        acceptance = [Fraction(s - 1, s) if s > 2 else Fraction(1) for s in widths]
        for budget in (0, 1, 2, 3, 5):
            # Enumerate waiting times separately from the panel state.
            completion = sum(
                prod(p * (1 - p) ** (count - 1) for p, count in zip(acceptance, counts))
                for counts in product(range(1, budget + 1), repeat=len(acceptance))
                if sum(counts) <= budget
            )
            # Independently propagate each individual proposal on full states.
            mass = {full: Fraction(1)}
            for _ in range(budget):
                following = defaultdict(Fraction)
                for panel, weight in mass.items():
                    if len(panel) == target:
                        following[panel] += weight
                        continue
                    rejection = len(panel) > 2
                    denominator = len(panel) if rejection else len(panel) - 1
                    accepted = Fraction(0)
                    for j in panel:
                        child = panel - {j}
                        transition = volume(child) / (denominator * volume(panel))
                        if transition:
                            following[child] += weight * transition
                        accepted += transition
                    following[panel] += weight * (1 - accepted)
                mass = {panel: weight for panel, weight in following.items() if weight}

            for columns in combinations(full, target):
                panel = frozenset(columns)
                assert mass.get(panel, 0) == completion * volume(panel) / comb(len(full) - 1, target - 1)
            failure = sum(weight for panel, weight in mass.items() if len(panel) > target)
            assert failure == 1 - completion
            assert failure <= Fraction(2 * (len(full) - target), budget + 1)
