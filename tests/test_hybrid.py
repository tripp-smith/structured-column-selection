from fractions import Fraction as F

import pytest

from structselect import hybrid_volume_sample, volume_sample
from structselect.cpqr import cpqr_set, det, selected_cols


FRAME = [[1, 0, 0], [0, F(3, 5), F(4, 5)]]


def test_square_panel_matches_existing_sampler():
    for seed in range(10):
        result = hybrid_volume_sample(FRAME, panel_size=2, seed=seed)
        assert result.ok
        assert result.panel == volume_sample(FRAME, seed=seed)
        assert result.selected == result.panel.selected


def test_full_panel_reconstructs_exactly():
    result = hybrid_volume_sample(FRAME, panel_size=3, max_proposals=0)
    assert result.ok
    assert result.selected == (0, 2)
    assert result.panel.gram_determinant == 1
    for j, coefficients in result.coefficients:
        assert all(abs(c) <= 1 for c in coefficients)
        assert [sum(row[i] * c for i, c in zip(result.selected, coefficients))
                for row in FRAME] == [row[j] for row in FRAME]


def test_empty_frame_and_sampling_budget():
    result = hybrid_volume_sample([], n_columns=4, panel_size=2)
    assert result.ok and result.selected == ()
    assert len(result.panel.selected) == 2
    fail = hybrid_volume_sample(FRAME, panel_size=2, max_proposals=0)
    assert fail.status == "sampling_budget_exhausted" and fail.selected is None


@pytest.mark.parametrize("kwargs", [{"panel_size": 1}, {"panel_size": 4}, {"max_swaps": -1}])
def test_invalid_parameters(kwargs):
    with pytest.raises(ValueError):
        hybrid_volume_sample(FRAME, **kwargs)


@pytest.fixture
def exchange_frame():
    return [[F(599, 837), F(-22, 279), F(-86, 279), F(368, 837), F(368, 837)],
            [F(-2, 9), F(1, 3), F(2, 3), F(4, 9), F(4, 9)]]


def test_strict_swap_and_refinement_budget(exchange_frame):
    frame = exchange_frame
    result = hybrid_volume_sample(frame, panel_size=5, max_swaps=1)
    assert result.ok and result.swaps == 1 and result.selected == (2, 3)
    baseline = cpqr_set(frame)
    assert baseline == [0, 3]
    assert abs(det(selected_cols(frame, result.selected))) > abs(det(selected_cols(frame, baseline)))
    for j, coefficients in result.coefficients:
        assert all(abs(c) <= 1 for c in coefficients)
        assert [sum(row[i] * c for i, c in zip(result.selected, coefficients))
                for row in frame] == [row[j] for row in frame]
    fail = hybrid_volume_sample(frame, panel_size=5, max_swaps=0)
    assert fail.status == "refinement_budget_exhausted" and fail.selected is None


def test_stopped_panel_reports_exact_deletion_probabilities():
    # Exactly rank one with a zero column. Independently compute the determinant
    # ratio for each deletion directly from the remaining row, not from LDL.
    row = [F(3, 5), F(4, 5), F(0), F(0)]
    for seed in range(10):
        result = hybrid_volume_sample([row], panel_size=2, seed=seed)
        assert result.ok and len(result.panel.selected) == 2
        retained = set(range(len(row)))
        for step in result.panel.deletions:
            before = sum(row[j] ** 2 for j in retained)
            retained.remove(step["removed"])
            after = sum(row[j] ** 2 for j in retained)
            assert step["determinant_ratio"] == after / before
            assert step["deletion_probability"] == after / before / len(retained)
        assert result.panel.gram_determinant == sum(row[j] ** 2 for j in retained)


@pytest.mark.parametrize("limit", [0, -1, F(99, 100), 1.0, True, "1/0", "nan"])
def test_reject_invalid_coefficient_limit(limit):
    with pytest.raises(ValueError, match="coefficient_limit"):
        hybrid_volume_sample(FRAME, coefficient_limit=limit)


def test_exact_relaxed_exchange_boundary(exchange_frame):
    frame = exchange_frame
    boundary = F(30, 29)
    below = boundary - F(1, 10**40)
    at = hybrid_volume_sample(frame, panel_size=5, max_swaps=0, coefficient_limit="30/29")
    assert at.selected == (0, 3) and at.coefficient_limit == boundary
    assert dict(at.coefficients)[2] == (F(-30, 29), F(57, 58))
    for j, coefficients in at.coefficients:
        for i, value in enumerate(coefficients):
            replacement = list(at.selected)
            replacement[i] = j
            assert abs(value) == abs(det(selected_cols(frame, replacement)) /
                                     det(selected_cols(frame, at.selected))) <= boundary
    fail = hybrid_volume_sample(frame, panel_size=5, max_swaps=0, coefficient_limit=below)
    assert fail.status == "refinement_budget_exhausted" and fail.selected is None
    assert fail.coefficient_limit == below and not fail.coefficients
    after = hybrid_volume_sample(frame, panel_size=5, max_swaps=1, coefficient_limit=below)
    assert after.ok and after.swaps == 1 and after.selected == (2, 3)
    assert abs(det(selected_cols(frame, after.selected))) == boundary * abs(
        det(selected_cols(frame, at.selected)))
    assert hybrid_volume_sample(frame, panel_size=5).coefficient_limit == 1
