"""Stopped exact volume sampling followed by certified column exchanges."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import comb

from structselect.volume_exact import _ldl
from structselect.volume_sampling import VolumeSample, _dot, _frame, _sample_panel, _solve


@dataclass(frozen=True)
class HybridSample:
    panel: VolumeSample
    selected: tuple[int, ...] | None
    status: str
    swaps: int
    coefficients: tuple[tuple[int, tuple[Fraction, ...]], ...] = ()
    coefficient_limit: Fraction = Fraction(1)

    @property
    def ok(self):
        return self.status == "success"


def _greedy_basis(columns, k):
    """Exact Gram–Schmidt residual pivoting with least-index ties."""
    residuals = dict(columns)
    selected = []
    for _ in range(k):
        pivot = max(residuals, key=lambda j: (_dot(residuals[j], residuals[j]), -j))
        v = residuals.pop(pivot)
        energy = _dot(v, v)
        if energy <= 0:
            raise ArithmeticError("stopped panel lost row rank")
        selected.append(pivot)
        for j, r in residuals.items():
            scale = _dot(v, r) / energy
            residuals[j] = [x - scale * y for x, y in zip(r, v)]
    return sorted(selected)


def hybrid_volume_sample(
    rows, *, panel_size=None, seed=0, max_proposals=1_000_000,
    max_swaps=1000, n_columns=None, coefficient_limit=1,
):
    """Sample a rational Parseval panel and refine its greedy basis.

    The default panel width is min(n, k * ceil(log2(k + 1))). Each accepted
    exchange strictly increases the absolute determinant. Success certifies
    coefficients of magnitude at most coefficient_limit for all panel columns.
    The exact rational limit f must be at least one. The squared-energy
    transfer factor is 1 + k*(panel_size-k)*f**2.
    Budget exhaustion returns no selected basis.
    """
    if isinstance(coefficient_limit, bool) or not isinstance(coefficient_limit, (int, str, Fraction)):
        raise ValueError("coefficient_limit must be an exact rational >= 1")
    try:
        limit = Fraction(coefficient_limit)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("coefficient_limit must be an exact rational >= 1") from exc
    if limit < 1:
        raise ValueError("coefficient_limit must be at least one")
    a, k, n = _frame(rows, n_columns)
    if panel_size is None:
        panel_size = min(n, k * k.bit_length())
    if type(panel_size) is not int or not k <= panel_size <= n:
        raise ValueError("panel_size must be an integer between row count and width")
    if type(max_swaps) is not int or max_swaps < 0:
        raise ValueError("max_swaps must be a nonnegative integer")
    panel = _sample_panel(a, k, n, panel_size, seed, max_proposals)
    if not panel.ok:
        return HybridSample(panel, None, "sampling_budget_exhausted", 0, coefficient_limit=limit)
    columns = {j: [row[j] for row in a] for j in panel.selected}
    chosen = _greedy_basis(columns, k)
    # No basis can recur. A cap of choose(m,k)-1 permits the final check.
    for swaps in range(min(max_swaps + 1, comb(panel_size, k))):
        basis = [columns[j] for j in chosen]
        factor = _ldl([[_dot(u, v) for v in basis] for u in basis])
        if factor is None:
            raise ArithmeticError("refinement lost basis rank")
        coefficients = []
        exchange = None
        for j, column in columns.items():
            if j in chosen:
                continue
            c = tuple(_solve(*factor, [_dot(v, column) for v in basis]))
            violating = next((i for i, value in enumerate(c) if abs(value) > limit), None)
            if violating is not None:
                exchange = (violating, j)
                break
            coefficients.append((j, c))
        if exchange is None:
            return HybridSample(panel, tuple(chosen), "success", swaps, tuple(coefficients), limit)
        if swaps == max_swaps:
            return HybridSample(panel, None, "refinement_budget_exhausted", swaps, coefficient_limit=limit)
        i, j = exchange
        chosen[i] = j
        chosen.sort()
    raise AssertionError("strict volume growth revisited a basis")
