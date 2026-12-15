"""Independent checks of grouped basis weights and inverse spectral intervals."""

import json
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path

import pytest

from experiments.panel_comparison import Comparison
from structselect import hybrid_volume_sample
from structselect.cpqr import cpqr_set, det, selected_cols


def test_comparison_against_uncompressed_adverse_witness():
    case = Comparison("adverse38", 24)
    a = list(map(list, zip(*case.v)))
    assert sorted(case.greedy(case.domain, "cpqr")) == cpqr_set(a) == [0, 1, 2]
    assert case.greedy(case.domain, "bs") == case.greedy(case.domain, "fdvs") == (0, 7, 5)
    for limit in (F(1), F(11, 10)):
        actual = hybrid_volume_sample(a, panel_size=8, coefficient_limit=limit)
        assert case.refine(case.domain, limit, 4) == (actual.selected, actual.swaps)
    assert case.refine(case.domain, F(1), 0) == (None, 0)
    for basis, mass in zip(case.bases, case.mass):
        assert det(selected_cols(a, basis))**2 == mass


@pytest.mark.parametrize("name", ["equal_volume", "singular", "adverse38", "wide2", "scaled38"])
def test_grouped_certificate(name):
    case = Comparison(name, 20)
    assert case.greedy(case.domain, "bs") == case.greedy(case.domain, "fdvs")
    if name == "wide2":
        assert case.n == 8196
        assert case.greedy(case.domain, "cpqr") == (0, 1, 2, 3)
    for basis in {tuple(sorted(case.greedy(case.domain, r))) for r in ("cpqr", "bs")}:
        check_score(case, basis, case.metrics(basis))


def test_frozen_panel_scores():
    path = Path(__file__).resolve().parents[1] / "experiments" / "panel_comparison_seed12014.json"
    report = json.loads(path.read_text())
    config = report["config"]
    assert set(report["frames"]) == set(config["frames"])
    for name, rows in report["frames"].items():
        case = Comparison(name, config["spectral_bisections"])
        assert len(rows) == 3 + len(config["seeds"]) * (2 + 2 * len(config["limits"]))
        for row in rows:
            assert row["status"] == "success"
            check_score(case, tuple(sorted(row["basis"])), row)


def check_score(case, basis, result):
    gram = [[sum(case.w[j] * case.v[j][i] * case.v[j][l] for j in basis)
             * case.scale**2 for l in range(case.k)] for i in range(case.k)]
    d = det(gram)
    assert F(result["determinant_sq"]) == d
    count = prod(case.count[j] for j in basis)
    assert case.mass[case.bases.index(basis)] == count * d / case.scale**(2*case.k)

    def principal(matrix, indices):
        return det([[matrix[i][j] for j in indices] for i in indices])

    trace = sum(principal(gram, s) for s in combinations(range(case.k), case.k-1)) / d
    assert F(result["inverse_frob_sq"]) == trace
    lo, hi = map(F, result["inverse_spectral_sq"])
    assert trace / case.k <= lo <= hi <= trace
    assert hi-lo <= trace / 2**case.bits

    # Sylvester's criterion is independent of the LDL bisection.
    def minors(t):
        g = [[t*x-int(i == j) for j, x in enumerate(row)] for i, row in enumerate(gram)]
        return [principal(g, range(i+1)) for i in range(case.k)]

    assert min(minors(lo)) <= 0
    assert min(minors(hi)) > 0


def test_unresolved_ranking_and_amplification_failure_are_visible():
    config = {"seeds": [12014], "amplification": 4, "proposal_cap": 1,
              "swap_cap": 0, "limits": ["1"]}
    case = Comparison("adverse38", 0)
    rows = case.compare(config)
    assert any(r["status"] == "sampling_budget_exhausted" for r in rows)
    assert any(r["status"] == "refinement_budget_exhausted" for r in rows)
    config["proposal_cap"] = 4
    assert any(r["status"] == "unresolved_spectral_order" for r in case.compare(config))
