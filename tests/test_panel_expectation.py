"""Compare finite deletion paths, exact solves and cofactor corrections."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

import pytest

from structselect.cpqr import cpqr_set, det, first_pivot
from structselect.volume_exact import _ldl
from structselect.volume_sampling import _solve


def gram(a, h):
    return [[sum((x[j] * y[j] for j in h), F()) for y in a] for x in a]


def cofactor(g, i, j):
    return (-1) ** (i+j) * det([row[:i] + row[i+1:]
                                 for r, row in enumerate(g) if r != j])


def check_panels(a, m):
    k, n = len(a), len(a[0])
    full = tuple(range(n))
    ambient = gram(a, full)
    q = comb(n-k, m-k) * det(ambient)
    assert q > 0
    # Sum the probabilities of all paths instead of assuming the endpoint law.
    mass = {full: F(1)}
    for width in range(n, m, -1):
        child = {}
        for h, weight in mass.items():
            denominator = (width-k) * det(gram(a, h))
            for j in combinations(h, width-1):
                volume = det(gram(a, j))
                if volume:
                    child[j] = child.get(j, F()) + weight * volume / denominator
        mass = child
    assert sum(mass.values()) == 1
    actual, defect = ([[F() for _ in a] for _ in a] for _ in range(2))
    for h in combinations(full, m):
        g = gram(a, h)
        p = mass.get(h, F())
        assert p == det(g) / q
        factor = _ldl(g)
        assert bool(factor) == bool(p)
        for j in range(k):
            if p:
                x = _solve(*factor, [F(i == j) for i in range(k)])
            for i in range(k):
                if p:
                    actual[i][j] += p * x[i]
                else:
                    defect[i][j] += cofactor(g, i, j) / q
    for i in range(k):
        for j in range(k):
            rhs = F(n+1-k, m+1-k) * cofactor(ambient, i, j) / det(ambient)
            assert actual[i][j] + defect[i][j] == rhs
    return actual, defect


@pytest.mark.parametrize("a", [
    [[F(3, 5), F(4, 5), 0, 0]],
    [[F(3, 5), F(4, 5), 0, 0], [0, 0, F(3, 5), F(4, 5)]],
    [[F(1, 3), F(2, 3), F(2, 3), 0], [F(2, 3), F(1, 3), F(-2, 3), 0]],
    [[1, 1, 0, 0, 0], [1, 1, 1, 0, 0]],  # nonorthogonal, off-diagonal defect
    [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]],
])
def test_all_panel_widths(a):
    for m in range(len(a), len(a[0])+1):
        _, defect = check_panels(a, m)
        if m == len(a[0]):
            assert not any(map(any, defect))


def test_singular_panel_correction():
    a = [[F(3, 5), F(4, 5), 0, 0], [0, 0, 1, 0]]
    actual, defect = check_panels(a, 3)
    assert actual == [[F(3, 2), 0], [0, 1]]
    assert defect == [[0, 0], [0, F(1, 2)]]


def test_shear_preserves_normalized_mass_and_changes_pivots():
    a = [[F(3, 5), F(4, 5), 0, 0], [0, 0, 1, 0]]
    # W = [[2, 1], [0, 1]]. A shear and nonuniform scaling.
    b = [[2*x + y for x, y in zip(*a)], a[1]]
    for size in range(2, 5):
        for h in combinations(range(4), size):
            assert det(gram(b, h)) == 4 * det(gram(a, h))
        check_panels(b, size)
    # Compare first pivots separately since cpqr_set sorts the result.
    assert first_pivot(a) == 2 and first_pivot(b) == 1
    assert cpqr_set(a) == cpqr_set(b) == [1, 2]


def test_shifted_threshold_and_refined_energy_by_principal_minors():
    from structselect import hybrid_volume_sample

    a = [[F(1, 3), F(2, 3), F(2, 3), 0], [F(2, 3), F(1, 3), F(-2, 3), 0]]
    k, n = 2, 4

    def good(g, t):
        shift = [[t*v - (i == j) for j, v in enumerate(r)] for i, r in enumerate(g)]
        return shift[0][0] >= 0 and shift[1][1] >= 0 and det(shift) >= 0

    for m in range(k, n+1):
        for delta in (F(1, 10), F(1, 2), F(9, 10)):
            t = 1 + F(k*(n-m), m+1-k) / delta
            mass = sum(det(g) / comb(n-k, m-k)
                       for h in combinations(range(n), m)
                       if good(g := gram(a, h), t))
            assert mass >= 1-delta
            for f in (F(1), F(11, 10)):
                for seed in range(5):
                    result = hybrid_volume_sample(a, panel_size=m, seed=seed,
                        max_swaps=comb(m, k)-1, coefficient_limit=f)
                    assert result.ok
                    if good(gram(a, result.panel.selected), t):
                        assert good(gram(a, result.selected), t*(1+k*(m-k)*f**2))
