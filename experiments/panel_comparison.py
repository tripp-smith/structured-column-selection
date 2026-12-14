"""Frozen, exact comparison of square selection on small or grouped frames.

A group of r identical columns sqrt(w)*v is stored as (v,w,r).
This lets us include the algebraic wide completion without rounding.
A proposal here draws one basis from the enumerated law. Uniform padding
then gives a stopped panel. These are not reverse-deletion work counts.
"""

from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import prod
from pathlib import Path
import platform
from random import Random

from structselect.provenance import require_clean_worktree
from structselect.volume_exact import _ldl
from structselect.volume_sampling import _dot, _solve, _weighted_index
from structselect.wide_cpqr import parameters, triangular_block

ROOT = Path(__file__).resolve().parent
CONFIG = ROOT / "config" / "panel_comparison.json"
WITNESS = ROOT / "cpqr_r_gt_1_witness_3_8.json"


def fixture(name):
    """Return whitened columns and the scale of the raw input."""
    if name == "wide2":
        k, _, _, _, t, _ = parameters(2)
        r, _ = triangular_block(2)
        lower, d = _ldl([[F(i == j) - _dot(x, y) for j, y in enumerate(r)]
                         for i, x in enumerate(r)])
        groups = [(v, F(1), 1) for v in zip(*r)]
        groups += [(v, w/t, t) for v, w in zip(zip(*lower), d)]
    elif name in ("adverse38", "scaled38"):
        a = json.loads(WITNESS.read_text())["witness_Q"]
        groups = [(tuple(map(F, v)), F(1), 1) for v in zip(*a)]
    elif name == "equal_volume":
        groups = [((F(1), F(0)), F(1, 4), 4), ((F(0), F(1)), F(1, 4), 4)]
    elif name == "singular":
        groups = [((F(3, 5), F(0)), F(1), 1), ((F(4, 5), F(0)), F(1), 1),
                  ((F(0), F(1)), F(1), 1), ((F(0), F(0)), F(1), 2)]
    else:
        raise ValueError(name)
    return groups, F(11, 10) if name == "scaled38" else F(1)


class Comparison:
    def __init__(self, name, bits):
        groups, self.scale = fixture(name)
        self.v, self.w, self.count = zip(*groups)
        self.k, self.n = len(self.v[0]), sum(self.count)
        self.domain = tuple(range(len(groups)))
        self.bits = bits
        for i in range(self.k):
            for j in range(self.k):
                if sum(r*w*x[i]*x[j] for x, w, r in groups) != int(i == j):
                    raise ValueError("fixture is not Parseval")
        self.bases, self.mass = [], []
        for basis in combinations(self.domain, self.k):
            factor = _ldl(self.gram(basis))
            if factor:
                self.bases.append(basis)
                self.mass.append(prod(factor[1]) * prod(self.w[j]*self.count[j] for j in basis))
        if sum(self.mass) != 1:
            raise ArithmeticError("bad volume normalization")
        self.metrics = lru_cache(maxsize=None)(self._metrics)

    def gram(self, basis):
        return [[_dot(self.v[i], self.v[j]) for j in basis] for i in basis]

    def coordinates(self, basis, j):
        return _solve(*_ldl(self.gram(basis)), [_dot(self.v[i], self.v[j]) for i in basis])

    def trace(self, basis):
        l, d = _ldl(self.gram(basis))
        return sum(_solve(l, d, [F(t == i) for t in basis])[a] / self.w[i]
                   for a, i in enumerate(basis))

    def greedy(self, domain, rule, margins=None):
        chosen = []
        for _ in range(self.k):
            scores = []
            for j in domain:
                if j in chosen:
                    continue
                if rule == "fdvs":
                    # Direct prefix solves, independent of the residual update.
                    candidate = chosen + [j]
                    if _ldl(self.gram(candidate)):
                        scores.append((self.trace(candidate), j))
                    continue
                c = self.coordinates(chosen, j)
                residual = self.w[j] * (_dot(self.v[j], self.v[j]) -
                    sum(a*_dot(self.v[i], self.v[j]) for a, i in zip(c, chosen)))
                if not residual:
                    continue
                if rule == "cpqr":
                    score = -residual
                elif rule == "bs":
                    # Damle (2607.13532), Eq. 2.4.
                    score = (1 + sum(a*a*self.w[j]/self.w[i]
                                     for a, i in zip(c, chosen))) / residual
                else:
                    raise ValueError(rule)
                scores.append((score, j))
            scores.sort()
            if margins is not None:
                # Margins compare distinct groups. Replicas within a group tie.
                margins.append(str(scores[1][0] - scores[0][0]) if len(scores) > 1 else None)
            chosen.append(scores[0][1])
        return tuple(chosen)

    def panel(self, basis, width, rng):
        # One labelled copy per basis group was sampled. Exchangeability
        # allows removing that copy before uniform completion.
        if width == self.n:
            return self.domain
        counts = [c - (i in basis) for i, c in enumerate(self.count)]
        active = set(basis)
        for _ in range(width-self.k):
            j = _weighted_index(rng, list(map(F, counts)))
            active.add(j)
            counts[j] -= 1
        return tuple(sorted(active))

    def refine(self, domain, limit, budget):
        chosen = sorted(self.greedy(domain, "cpqr"))
        for swaps in range(budget+1):
            exchange = next(((a, j) for j in domain if j not in chosen
                             for a, c in enumerate(self.coordinates(chosen, j))
                             if c*c*self.w[j] > limit**2*self.w[chosen[a]]), None)
            if exchange is None:
                return tuple(chosen), swaps
            if swaps == budget:
                return None, swaps
            a, j = exchange
            chosen[a] = j
            chosen.sort()

    def _metrics(self, basis):
        # t*G-I positive definite iff t exceeds squared spectral inverse norm.
        k = self.k
        g = [[sum(self.w[j]*self.v[j][i]*self.v[j][l] for j in basis)*self.scale**2
              for l in range(k)] for i in range(k)]
        trace = self.trace(basis)/self.scale**2
        lo, hi = trace/k, trace
        for _ in range(self.bits):
            mid = (lo+hi)/2
            if _ldl([[mid*x - int(i == j) for j, x in enumerate(row)]
                     for i, row in enumerate(g)]):
                hi = mid
            else:
                lo = mid
        return {"inverse_spectral_sq": [str(lo), str(hi)], "inverse_frob_sq": str(trace),
                "determinant_sq": str(prod(_ldl(g)[1]))}

    def compare(self, config):
        def record(method, basis, proposals=0, swaps=0, **params):
            row = dict(method=method, basis=basis, proposals=proposals, swaps=swaps, **params)
            if basis is not None:
                row.update(status="success", **self.metrics(tuple(sorted(basis))))
            else:
                row.setdefault("status", "refinement_budget_exhausted")
            return row

        margins = {rule: [] for rule in ("cpqr", "bs", "fdvs")}
        pivots = {r: self.greedy(self.domain, r, margins[r]) for r in margins}
        if pivots["bs"] != pivots["fdvs"]:
            raise ArithmeticError("inconsistent prefix objectives")
        rows = [record(r, b, score_gaps=margins[r]) for r, b in pivots.items()]
        for seed in config["seeds"]:
            rng = Random(seed)
            count = config["amplification"]
            draws = [self.bases[_weighted_index(rng, self.mass)]
                     for _ in range(min(count, config["proposal_cap"]))]
            if not draws:
                raise ValueError("positive proposal and draw counts required")
            rows.append(record("volume", draws[0], 1, seed=seed))
            # Resolve a spectral winner only if the intervals separate all
            # distinct competitors. Identical bases tie by draw order.
            intervals = {b: tuple(map(F, self.metrics(b)["inverse_spectral_sq"])) for b in draws}
            winner = min(intervals, key=lambda b: intervals[b][1])
            status = "success"
            if len(draws) < count:
                status = "sampling_budget_exhausted"
            elif any(intervals[winner][1] > lo for b, (lo, _) in intervals.items() if b != winner):
                status = "unresolved_spectral_order"
            rows.append(record("amplified", winner if status == "success" else None,
                               len(draws), seed=seed, draws=draws, status=status))
            for width in sorted({min(self.n, 2*self.k), self.n}):
                panel = self.panel(draws[0], width, rng)
                for limit in config["limits"]:
                    basis, swaps = self.refine(panel, F(limit), config["swap_cap"])
                    rows.append(record("hybrid", basis, int(width != self.n), swaps,
                                       seed=seed, width=width, groups=panel, limit=limit))
        return rows


def run():
    config = json.loads(CONFIG.read_text())
    modules = ("volume_exact", "volume_sampling", "wide_cpqr", "provenance")
    files = [CONFIG, WITNESS, Path(__file__), ROOT.parent / "lake-manifest.json",
             ROOT.parent / "pyproject.toml"]
    files.extend(ROOT.parent / "structselect" / f"{name}.py" for name in modules)
    return {"config": config, "python": platform.python_version(),
            "status": "Numerically observed on frozen fixtures. Not a theorem.",
            "sha256": {p.name: sha256(p.read_bytes()).hexdigest() for p in files},
            "frames": {name: Comparison(name, config["spectral_bisections"]).compare(config)
                       for name in config["frames"]}}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--canonical", action="store_true", help="require a clean source revision")
    args = parser.parse_args()
    revision = require_clean_worktree(ROOT.parent) if args.canonical else None
    report = run()
    if args.canonical and revision != require_clean_worktree(ROOT.parent):
        raise RuntimeError("source revision changed during generation")
    report["revision"] = revision
    print(json.dumps(report, sort_keys=True, indent=2))
