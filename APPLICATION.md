# Application layer status

Use `structselect.hybrid_volume_sample` on exact rational Parseval rows.
The default panel width is `min(n, k * ceil(log2(k + 1)))`. The function
also accepts an explicit `panel_size` between rank and width. It stops
reverse sampling at that width, chooses a least-index greedy basis, and
swaps in a column when one of its exact interpolation coefficients has
magnitude strictly greater than `coefficient_limit` (default 1). Pass an
integer, a rational string such as `"11/10"`, or a `fractions.Fraction`
at least 1. Floats and booleans are rejected. Equality passes the check.
The result records the exact limit even on failure. A successful result contains sorted basis
indices, panel evidence, the number of swaps, and coefficients for every
nonbasis panel column. Basis columns have the implied identity coefficients.

`max_proposals` and `max_swaps` apply to the sampling and refinement stages.
A result with either exhaustion status has no selected basis. Sampling
exhaustion also leaves the panel indices unavailable. The exact coefficients
certify the bound on the retained panel. A strict exchange increases volume,
so a basis cannot recur. A budget of `math.comb(panel_size, k) - 1`
covers all accepted exchanges. The final certificate check costs no swap.
This cap can be very large. The implementation makes no polynomial
swap-count or rational bit-cost claim.

The original `volume_sample` still targets square selections. On positive-rank
square panels the hybrid calls the same deletion implementation as that API.
Python uses seeded randomness and exact rational arithmetic. See
`tests/test_hybrid.py` for the independent deletion-ratio and reconstruction
checks.

Under the ideal stopped-panel law, the coefficient certificate transfers
the panel conditioning bound to any successful refinement. For rank
`k`, width `m`, limit `f` and `δ > 0`, the bound on squared inverse
spectral norm is `(1 + k*(n-m)/((m+1-k)*δ)) * (1 + k*(m-k)*f²)`.
A larger limit makes fewer coefficients eligible for exchange and weakens
the certificate. The [derivation](PANEL_SELECTION.md) also covers
conditioned frames, while the Python sampler requires Parseval rows.
The good-output mass is at least `1 - δ - β`, where `β` is the probability
of refinement failure under that law. Under fresh ideal random draws, a cap
of `B = max_proposals` gives a good-output mass of at least
`1 - δ - β - 2(n-m)/(B+1)` for input width `n` and panel width `m`.
A returned panel has the ideal conditional distribution whenever the
probability of completion is positive. The seeded Python API returns a
single reproducible trajectory. For an empty rank-zero target it succeeds
immediately. See the [proposal-budget contract](RESEARCH.md#stopped-volume-proposal-budget).

The PaperLib comparison includes three reproducible checks.

- `python3 experiments/sigma_min_tail.py` runs the tail census
  with NumPy from the development dependencies and prints the seed,
  finite-enumeration probabilities, and fit diagnostics.
- `python3 -m experiments.approx_frame_sanity` verifies the
  inverse-trace comparisons using exact rational LDLᵀ solves.
- `python3 experiments/hybrid_volume_sanity.py` verifies the
  stopped law and the least-squares obstructions on exact
  one-row examples.

Phase 5 adds a Python CPQR selector in `structselect/cpqr.py` and a
SPEC §8 census in `structselect/census.py`. The census writes
machine-readable records (`experiments/census_seed0.json`,
`experiments/census_wave1_*_seed1.json`,
`experiments/census_static_class_seed1.json`) with
`r_CPQR`, singular values, pivot trajectories, and optional
exhaustive optima. It is a
discovery witness, not a certified polynomial bound.

`tests/test_volume_normalization.py` enumerates squared maximal minors
for two rational orthogonal-row frames.

`tests/test_inverse_gram.py` enumerates `adj(A_J A_Jᵀ)` on the same
`2×3` frame and checks that the matrices sum to `2 I`. That calculation
is a diagnostic witness for Milestone C; the source of truth is
`milestoneC_inverse_gram_expectation`.

`tests/test_inverse_norm.py` enumerates `tr(adj(A_J A_Jᵀ))` on the
same `2×3` frame and checks that the traces sum to `4 = 2·(3-2+1)`.
That calculation is a diagnostic witness for Milestone D; the source
of truth is `milestoneD_expected_inv_frob_sq`.

`tests/test_cpqr.py` checks that CPQR on the `2×3` frame selects
`{0,2}` with `r_CPQR = 5/8`, that leverages sum to `2`, that the
first leverage is at least `k/n`, that residuals after `{0}` sum to
`1`, that `frame23` volume is `16/25 ≥ 1/3`, that `frame12` has
volume `16/25 ≥ 1/2`, and that orthogonal-row samples return `k`
columns. The source of truth for the selected set is
`frame23_cpqr_set`; the source of truth for the card identity is
`milestoneE_cpqr_card_eq`; the source of truth for residual energy is
`milestoneE_residual_energy`; the source of truth for the binomial
volume bound is `milestoneE_cpqr_volume_ge_binomial`; the source of
truth for the `k=1` volume bound is `milestoneE_k1_volume_ge`;
the source of truth for contraction and the last residual is
`milestoneE_mulVec_energy_le`, `milestoneE_col_energy_le`, and
`milestoneE_last_residual_ge`; the source of truth for the
pivot-Gram inverse trace bound is `milestoneE_pivot_gram_inv_trace_le`
(polynomial in `n`, exponential in `k`); residual monotonicity and
downdate are `milestoneE_residual_antitone` and
`milestoneE_residual_insert_downdate`; the Gram inverse-trace /
leave-one-out identity is
`milestoneE_gram_inv_trace_eq_sum_inv_residual`; the elementary
`σ_min ≥ 1/√tr` bound is `milestoneE_sigma_min_ge_inv_sqrt_trace`;
row-orthonormality of the implicit CPQR factor is
`milestoneE_gsR_mul_transpose`; the bidiagonal-`U` inverse-trace
bound is `milestoneE_bidiagonal_U_inv_trace_le` (hypothesis on `U`,
not a class of `A`, not Path 1); the binomial inverse-energy bound
is `milestoneE_cpqr_inv_energy_le_choose` (exponential / not
polynomial); the Path 3 complementary-dimension theorem is
`milestoneE_cpqr_inv_energy_le_of_minDim` (not Path 1).

`tests/test_cpqr_r_gt_1.py` re-certifies the `3×8` witness
`experiments/cpqr_r_gt_1_witness_3_8.json` in exact `Fraction`
arithmetic: `AAᵀ = I`, CPQR selects `{0,1,2}` with strictly positive
pivot margins, and `18‖A_J x‖² < ‖x‖²`, i.e. `r_CPQR > 1`. The Lean
source of truth is `frame38_mul_transpose`, `frame38_cpqr_set`, and
`frame38_inv_norm_lb` in `SmallInstanceChecks.lean` (`native_decide`;
not exported as a public structural theorem). The witness refutes
only the ideal `C = 1` bound: the certified inverse norm stays below
the named polynomial `512`, so Milestone E remains open. The `4×12`
record `experiments/cpqr_r_gt_1_numeric_4_12.json`
(`r_CPQR ≈ 1.236`) is a float observation and is not certified.

`structselect/certify.py` automates the SPEC §9 pipeline: Cayley
transform of a rational skew-symmetric matrix (coefficient
denominator `D`) and/or rational Givens rotations from Pythagorean
triples, then exact `AAᵀ = I`, unique CPQR pivot margins, and an
explicit rational test vector for `c · ‖A_J x‖² < ‖x‖²`. Tests in
`tests/test_certify.py` re-certify `frame38` both from the published
rationals and after Cayley re-parametrization of the float matrix.
The automation does not close Milestone E: `C = 1` witnesses stay
below the named polynomial, and Cayley rounding of the `4×12` float
record does not preserve `r_CPQR > 1`.

`structselect/adverse.py` and
`tests/test_adverse.py` record a Path 2 trapezoidal growth search
(`experiments/cpqr_adverse_ladder_seed20260816.json`). Tests check
row-orthonormality, pivot margins, and named-poly flags; they do
not assert a universal `r_CPQR` bound. The worst recorded instance
is `(k,n)=(8,24)` with inverse norm `≈ 30.98`, `r_CPQR ≈ 2.66`
(`≈ 0.17%` of the named polynomial). Growth looks polynomial
through `k = 8`. This is a witness, not a theorem.

When selectors are added, this document will separate:

- rigorously certified quantities linked to Lean statements; and
- empirical or heuristic diagnostics used for exploration.

## Exact coefficient-budget checks

`structselect.column_budget.check_column_budget(rows)` accepts a rational
unit upper triangular matrix and returns Fraction column masses, budget
status, solve-column energies, maximum solve entry, and explicit finite
stop/certification labels. Invalid shape or triangular structure raises
ValueError. It solves one RHS at a time and never forms an explicit inverse.
This checks coefficients only: it neither selects pivots nor certifies that
an input arises from a row-orthogonal CPQR frame. The tests independently
use the opposite multiplication recurrence and check exact products.


## Actual volume expectation verifier (2026-10-24)

`structselect.volume_exact.exact_volume_expectation(rows, max_subsets=10000)`
accepts a nonempty exact rational orthogonal-row frame (integers, rational
strings or Fraction entries). It enumerates k-subsets and factors each Gram
with rational LDLᵀ. One RHS is solved at a time to compute the inverse trace;
an explicit inverse is never formed. Singular terms have zero weight and
`inverse_trace=None`, rather than a fabricated successful inverse.

The result contains exact Fraction expectation, normalized mass, bound and
per-subset terms. `status=exhaustive_exact` certifies the finite computation.
An insufficient subset budget returns `status=budget_exhausted`,
`certified=False`, and no partial expectation. Invalid/non-Parseval inputs,
floats and ragged/empty matrices raise ValueError. The Lean theorem includes
k=0, while this Python diagnostic intentionally requires a nonempty matrix.
This is a bounded verification tool, not the efficient reverse sampler still
required by SPEC §5. No random seed or pivot claims are involved.

## Exact reverse volume sampler

`from structselect import volume_sample` is now the public sampling entrypoint:

```python
result = volume_sample(A, k, seed=42, max_proposals=1000000)
if result.ok:
    J = result.selected
    print(result.gram_determinant, result.inverse_trace)
else:
    assert result.selected is None  # explicit budget exhaustion
```

A must be a rectangular exact rational Parseval frame; k equals its row count.
Integers, rational strings and Fraction entries are accepted; floats and inputs
not satisfying AAᵀ=I exactly are rejected. An unexpected algebraic-invariant
failure raises ArithmeticError rather than returning a certified sample. For zero rows pass `n_columns=n`;
the selected set is empty. A square orthogonal frame needs no deletion proposals.
The result records exact deletion probabilities, modes, proposal and solve counts,
LDLᵀ downdates, final Gram determinant and inverse trace. `inverse_trace` is
‖A_J⁻¹‖_F² and gives the squared inverse-energy bound; no square root rounding
or spectral norm estimate is advertised. Failures have selected=None and no
inverse-trace certificate. k=0 returns trace 0 and determinant 1.

`python3 -m structselect frame.json --seed 42 --max-proposals 1000000`
accepts a JSON list of rational rows. It emits a deterministic JSON result plus
input/implementation hashes and Python version. Source changes during the run
are rejected. Exit 0 means success; budget exhaustion emits its
failure record with exit 2. Invalid input reports an error with exit 2. Runtime
and wall-clock timestamps are excluded from canonical output.

Mechanism: uniform rejection while more than 2k columns remain, then exact
weighted deletion on a projection Gram of size at most 2k. No k-subset enumeration
or explicit Gram inverse is used. Using the finite bound in `milestoneD_reverse_fast_proposal_sum_le`, the
unbounded hybrid is O(nk²) in expectation: fast-stage expected proposals are
`∑_{s=2k+1}^n s/(s-k) ≤ 2 max(n-2k,0)`, dense deletions ≤k, downdates n-k,
and at most 2k dense-initialization plus k final-certificate solves. The bounded
implementation has proposals≤budget, downdates≤n-k, dense dimension≤2k and
solves≤proposals+3k. These are arithmetic counts, not bit-complexity guarantees.

The distribution theorem concerns the ideal deletion kernel and ideal uniform
random draws. Python uses Random(seed); the RNG and code are not formally
extracted. Under ideal draws, trial counts have state-independent acceptance
probability (s-k)/s in the rejection stage; conditioning on the global proposal
budget succeeding therefore preserves the endpoint law. The Lean theorem does
not formalize that budget-conditioning argument. Exact finite-state tests check
it separately. No result returned after exhaustion is called a successful sample.

## Compressed wide-frame research checks

`structselect.wide_cpqr.compressed_certificate(m, max_dimension=64)` accepts
integer m≥2 and works in dimension k=m². It builds a rational triangular block
and an exact LDLᵀ factor of its complementary row Gram. Completion columns are
represented algebraically as L(:,q)√(Dq/t), repeated t=32k³ times; the reported
width is k+32k⁴. Pair products, tail-energy margins and the back-substitution
witness use Fraction arithmetic. The result's `certified=True` concerns these
finite compressed checks; it does not assert an all-parameter Lean family.
Its scope text says so. A separate integer cross-multiplication compares the
closed-form head `4mk(4k+2m+1)^(k-2)/(4k-1)^(k-1)` with `(2m/3)(4/3)^(m-1)`
at `m=2,3,4`. That comparison is not a whole-frame certificate.

If k exceeds the budget, the function returns `dimension_budget_exhausted` with
`certified=False` before factorization. Invalid inputs raise ValueError; a failed
algebraic invariant raises ArithmeticError. There is no random seed or explicit
inverse. Results are deterministic for fixed code and arguments. Large rational
bit growth remains possible within a dimension budget.

`growth_parameters(m)` performs scalar checks only, always reporting
`frame_certified=False`. Its proposed inverse lower scale and polynomial
comparison are conditional research diagnostics. They are not a certified
CPQR obstruction or a replacement for the public randomized sampler.

`tests/test_cssp_bridge.py` checks one exact rank-1 identity
`A - A_J T = E - E_J T` and the squared Frobenius comparison against
`(1 + |q|⁻¹)²`. It does not change the sampler.

`tests/test_increment_set.py` checks that the least-index increment
scores on the rational `2×3` frame select columns `{0, 2}`. It does not
change the sampler.

`tests/test_pivot_split.py` checks that, on one rational `2×5` frame,
the max-residual scores select column `1` after column `0` and the
increment scores select column `2`. It does not change the sampler.

`tests/test_equal_energy_pivot.py` checks that the rational `2×4`
Hadamard frame has column energy `1/2`, that both scores then select
column `1`, and that the inverse trace `4` is at most `6`. The same frame
compares image energy `(1/2) ‖x‖²` with `(1/6) ‖x‖²` on columns `{0, 1}`.
It does not change the sampler.

`tests/test_equal_energy_three.py` checks that the `3×3` identity has
inverse trace `3`, at most the three-column bound `5`. It does not change
the sampler.

`tests/test_equal_energy_k3.py` checks that `5n - 12 + 6/n` agrees with
that three-column expression at `k = 3` and that the identity satisfies
`‖x‖² ≤ 5 ‖A_J x‖²`. It does not change the sampler.

`tests/test_symmetric_completion.py` checks, on two rational pairs
`(R, C)` with `Cᵀ = C` and `C² = I - R Rᵀ`, the inner-product identity,
the energy sandwich `(1 - ‖R‖_F²) ‖w‖² ≤ ‖C w‖² ≤ ‖w‖²`, and the
perturbation bound `‖(C - I) v‖² ≤ ‖R‖_F⁴ ‖v‖²`. It does not change the
sampler.

`tests/test_triple_design.py` builds the weighted signed triple design
for `k = 3, 4, 5, 6` in exact integers and checks `V Vᵀ = 56 (n+2)(n+1) I`,
squared column length `14`, pairwise distinct columns, and the integer
inner-product bound `13` (normalized coherence `13/14`, attained). It
does not change the sampler.

`tests/test_scaled_block.py` checks the row-structure bound
`‖wideTriangular m‖_F² ≤ 5 / (16 k)` in exact rationals for
`m = 2, 3, 4`, the threshold inequality `1 / (4 (k-1)(k-2)) ≤ 9 / (16 k²)`
for `5 ≤ k ≤ 200`, and, on the `m = 3` instance with a floating
completion `C = (I - 9 R₀ R₀ᵀ)^{1/2}` and the triple design, that every
filler energy is below every scaled leading residual and that greedy
residual pivoting returns the leading prefix. It does not change the
sampler.

`tests/test_frame_coherence.py` builds the `m = 3` frame as in
`tests/test_scaled_block.py`, with `ε = 9 ‖R₀‖_F²` in exact rationals,
and checks every filler–filler normalized ratio against
`(13/14 + ε)/(1 - ε)` and every leading–filler ratio against
`(3(1 + 1/3)/√14 + ε)/√(1 - ε)`. It also checks that those ratios are
strictly below `1` on this instance. The displayed bounds may exceed
`1` for `m = 3`. Leading–leading pairs are not checked. It does not
change the sampler.

`tests/test_leading_coherence.py` builds `wideTriangular m` in exact
rationals for `m = 2, 3, 4` and checks every pair `i < j` by comparing
squares, `inner^2 * 1 ≤ (1/2 + 1/m)^2 * energy_i * energy_j`, and the
same comparison for `3 * wideTriangular m`. It does not change the sampler.

`tests/test_bounded_coherence.py` checks, in exact rationals, that
`83830/88970 < 19/20`, that `1/2 + 1/20 ≤ 19/20`, that
`(63/74 + 45/6400)^2 < (19/20)^2 * (6355/6400)`, and that
`(37/10)^2 < 14`. Those are the comparisons behind the coherence cap
`19/20`. The check is not a theorem and it does not run CPQR. It does
not change the sampler.

`experiments/census_joint_seed1.json` is a seed-1 float census of
orthogonal-row frames with leverage ratio at most 8 and normalized
coherence at most 0.9. The largest recorded `r_CPQR` is
`0.866025403784439`. The file is numeric. It does not close Milestone E,
and it does not change the sampler.

`tests/test_joint_pair.py` checks the two-column inverse-trace constant
in exact rationals. The `2×2` identity has inverse trace `2`, and the
parameters `ℓ = 2/3`, `c = ±1/3` have determinant `1/3` and inverse
trace `4`. Both meet `2 τ^2 n / (k (1 - ρ^2))` at the stated
parameters. The check is not a theorem and it does not run CPQR. It does
not change the sampler.

`tests/test_joint_cpqr_prefix.py` runs `structselect.cpqr` on the `2×2`
identity. CPQR returns both columns, and the inverse trace of that Gram
is `2`, matching `2 τ^2 n / (k (1 - ρ^2))` at `τ = 1`, `ρ = 0`, `k = 2`,
`n = 2`. The check is not the theorem. It does not change the sampler.

`tests/test_joint_rayleigh.py` runs `structselect.cpqr` on the same
`2×2` identity. CPQR returns both columns. For `x = (1, 0)`,
`‖A_J x‖² = ‖x‖²`. The coefficient `k (1 - ρ^2) / (2 τ^2 n)` equals
`1/2` at `τ = 1`, `ρ = 0`, `k = 2`, `n = 2`, and `1/2 · ‖x‖² ≤ ‖A_J x‖²`.
The check does not assert that the coefficient meets the quotient. It is
not the theorem. It does not change the sampler.

`tests/test_joint_three.py` runs `structselect.cpqr` on the `3×3`
identity. CPQR returns three columns, and the Gram inverse trace is `3`.
The formula at `τ = 1`, `ρ = 0`, `k = 3`, `n = 3` equals `5`, and
`3 ≤ 5`. The check does not assert that the trace equals `5`. It is not
the theorem. It does not change the sampler.

`tests/test_joint_k3.py` runs `structselect.cpqr` on the `3×3` identity.
CPQR returns three columns, and the Gram inverse trace is `3`. The bound
at `τ = 1`, `ρ = 0`, `n = 3` equals `5`, and for `x = (1, 0, 0)` one has
`‖x‖² ≤ 5 ‖A_J x‖²`. The check does not assert that the trace equals `5`.
It is not the theorem. It does not change the sampler.

`tests/test_cpqr_step.py` runs `structselect.cpqr` on the `3×3` identity.
The length-2 Gram is `I₂` and its inverse trace is `2`. At `B = 2`,
`τ = 1`, `k = 3`, `n = 3`, `t = 2` the step bound equals `5`. The
length-3 inverse trace is `3`, and `3 ≤ 5`. The check does not assert
equality. It is not the theorem. It does not change the sampler.

`tests/test_cpqr_recurrence.py` runs `structselect.cpqr` on identities
with `τ = 1` and `ρ = 0`. At `k = n = 2` the bound and the inverse trace
are both `2`. At `k = n = 3` the bounds are `2` then `5`, and the inverse
trace is `3 ≤ 5`. At `k = n = 4` the bounds are `2`, `5`, then `11`, and
the inverse trace is `4 ≤ 11`. Equality of the trace and the bound is
asserted only for the `2×2` identity. It is not the theorem. It does not
change the sampler.

`tests/test_cpqr_step_tight.py` runs `structselect.cpqr` on the `3×3`
identity. The length-2 inverse trace is `2`. The tight bound at
`B = 2`, `τ = 1`, `k = n = 3`, `t = 2` equals `3`. The length-3
inverse trace equals `3`. The old bound `2 + (1 + 2) · 1` equals `5`,
and `3 < 5`. The check is not the theorem. The new bound is not claimed
sharp in general. It does not change the sampler.

`tests/test_square_equal_trace.py` runs `structselect.cpqr` on the
`k × k` identity at `ρ = 0`. For `k = 3` the bound and the inverse
trace are both `3`. For `k = 4` they are both `4`. Column energies are
equal, so the leverage ratio is `1`, and off-diagonal inner products
are `0`. The check is not the theorem. The Lean statement is square
and equal-leverage only. It is not a polynomial bound for rectangular
matrices or for `τ > 1`. For `τ > 1` the recurrence `T ↦ 1 + τ T` is
still exponential. The wide adverse family is outside this class. It
does not close outcome 3. It does not change the sampler.

`tests/test_cpqr_recurrence_tight.py` runs `structselect.cpqr` on square
identities at `τ = 1` and `ρ = 0`. Column energies are equal and
off-diagonal inner products are `0`. At `k = n = 3` the tight bounds and
the prefix inverse traces are `2` then `3`. The loose successor at length
`3` is `5`, and `3 < 5`. At `k = n = 4` the tight bounds and the inverse
traces are `2`, `3`, `4`. The loose value at length `4` is `11`, and
`4 < 11`. This rational check is not the theorem. The recurrence is not a
polynomial in `k`. When `n = k` and `τ > 1`, each pivot sends `B` to
`1 + τ B`, which is still exponential in the number of pivots. When
`n > k`, the factor `(n - s) / (k - s)` is not a polynomial bound. It
does not close outcome 3. The loose recurrence is unchanged. Phase AR
remains the square equal-leverage closed form. It does not change the
sampler.

`tests/test_majorant_growth.py` evaluates `jointTraceBoundTight` at
`n = k`, `τ = 2`, `ρ = 0` with `fractions.Fraction`. The value at
`t = 2` is `8` and the successor is `(1 + 2 B)`. At `k = 4` the value
is `35` and `2^5 = 32`. At `k = 6` the value is at least `2^7`. This
rational check is not the theorem. It lower-bounds the majorant only.
It is not a CPQR inverse trace. The identity at `τ = 1` still has
inverse trace `k`. The phase-AI census did not see `r_CPQR` growth.
Outcome 3 stays open because a lower bound on this majorant is not a
matrix counterexample inside the joint class, and the majorant is not a
polynomial theorem. It does not change the sampler.

`tests/test_equal_majorant.py` evaluates `jointTraceBoundTight` at
`n = 2k`, `τ = 1`, `ρ = 0` with `fractions.Fraction`. The value at
`t = 2` is `4` and the successor is `(1 + (k / n) B) (n - (t - 1)) / (k - (t - 1))`.
At `k = 4` the value is `55/2` and `2^4 / 4 = 4`. At `k = 2` the value
is `4`. This rational check is not the theorem. It lower-bounds the
majorant only. It is not a CPQR inverse trace. Phase AR's square bound
is unchanged and still polynomial. Outcome 3 stays open: a lower bound
on this majorant is not a matrix counterexample, and this majorant is
not a polynomial theorem for the equal-leverage class. It does not
change the sampler.

`tests/test_square_trace_eq.py` runs `structselect.cpqr` on square
orthogonal-row matrices with `fractions.Fraction`. For the `k × k`
identity at `k = 2` and `k = 3`, the CPQR set has size `k` and the Gram
inverse trace equals `k`. For the `2 × 2` rotation with rows
`(3/5, -4/5)` and `(4/5, 3/5)`, the rows are orthonormal, the column
inner product is `0`, the CPQR set has size `2`, and the Gram inverse
trace equals `2`. This rational check is not the theorem. Square only.
The Gram is the identity. Rectangular matrices are not included. The
equal-leverage majorant at `n = 2k` is still not a polynomial. It does
not close outcome 3. It does not change the sampler.

`tests/test_codim_one.py` evaluates the tight majorant at `n = k + 1`,
`τ = 1`, and `ρ = 0` with `fractions.Fraction`. At `k = 2` the value is
`3` and the bound is `16`. At `k = 3` the values are `8/3` then `6`, and
the bound is `26`. At `k = 4` the value at `t = 4` is at most `38`. This
rational check is not the theorem. It bounds the majorant at `n = k + 1`.
It is not a CPQR inverse trace by itself. This is one extra column, not
a general `n`. Phase AU still says the majorant at `n = 2k` is not
polynomial. Phase AV still says the square trace equals `k`. It does not
close outcome 3. It does not change the sampler.

`tests/test_codim_two.py` evaluates the tight majorant at `n = k + 2`,
`τ = 1`, and `ρ = 0` with `fractions.Fraction`. At `k = 2` the value
and the bound are both `4`. At `k = 3` the value at `t = 3` is `9` and
the bound is `13`. At `k = 4` the value at `t = 4` is `15` and the
bound is `27`. This rational check is not the theorem. It bounds the
majorant at `n = k + 2`. It is not itself a CPQR inverse trace. This is
two extra columns, not a general `n`. One extra column stays phase AW.
The aspect-2 majorant stays non-polynomial. The square trace stays
exactly `k`. It does not close outcome 3. It does not change the sampler.

`tests/test_fixed_codim_bound.py` evaluates
`(2 * (2k)^(k + 1) + k * (2k)^k) / k!` with `fractions.Fraction`. At
`k = 4` the value is `81920/24` and `2^6 = 64`. At `k = 6`, `2^8` is at
most the value. This rational check is not the theorem. It lower-bounds
the phase-AY expression at `r = k` and `ρ = 0`. It is not a CPQR inverse
trace. For each fixed `r` the phase-AY upper bound remains a polynomial
in `k`. Outcome 3 stays open: a lower bound on this expression is not a
matrix counterexample, and the expression is not a joint polynomial in
`n` and `k`. This is the last phase of the AB–AZ cadence. Outcomes 1
and 3 remain open. It does not change the sampler.

`tests/test_fixed_codim.py` evaluates the tight majorant at `n = k + r`,
`τ = 1`, and `ρ = 0` with `fractions.Fraction`. The value at `t = k` is
at most `(2 (k + r) ^ (r + 1) + k (k + r) ^ r) / r!`. At `r = 1`, `k = 2`
the value is `3`. At `r = 2`, `k = 2` the value is `4`. At `r = 2`,
`k = 4` the value is `15`. This rational check is not the theorem. The
bound is uniform in `r` and looser than the phase-AW and phase-AX bounds.
For fixed `r` it is a polynomial in `k`. It is not a joint polynomial in
`n` and `k`. The majorant at `n = 2k` is still not polynomial. It does
not close outcome 3. It does not change the sampler.

`tests/test_design_frame.py` checks that a rational `2×2` leading block,
a rational completion, and a design of four rational orthonormal bases
scaled by `1/2` give `W Wᵀ = I`, `[R | C W] [R | C W]ᵀ = I`, filler
energies at most `k ‖w‖²`, and pairwise non-parallel filler columns. It
does not change the sampler.

`tests/test_normalized_coherence.py` checks that two copies of one
nonzero rational column have coherence ratio `1`, and that the `m = 2`
triangular Frobenius energy is at most `1/4` while the row count exceeds
that energy. It does not change the sampler.

`tests/test_wide_incoherent_escape.py` checks that the `m = 2`
triangular block has column energy at most `1 / (2k)` and that its
off-diagonal inner products obey the same bound. It does not change the
sampler.

`tests/test_equal_energy_third_pivot.py` checks that the integer `3×6`
columns have row Gram `34 I` and squared length `17`, that columns `2`
and `3` tie for the second residual, and that the `2×2` inverse after
`{0, 2}` sends the max residual to column `3` and the min ratio to
column `5`. It does not change the sampler.

`tests/test_equal_energy_block_split.py` checks that the integer `3×6`
columns have row Gram `100 I`, energy ratio `1`, block inner product
`31`, and that the `2×2` inverse sends the max residual to column `5`
and the min ratio to column `3`. It does not change the sampler.

`tests/test_orthogonal_block_pivot.py` checks that the `3×3` identity
ratio matches `(2e - r) / (e r)` and that `13/8 > 37/24` at `k = 3`,
`n = 6`, and `λ_min = 2/5`. That comparison is a failed estimate. It
does not change the sampler.

`tests/test_leverage_ratio_split.py` checks that the integer `2×5`
columns have energy ratio `32/13`, common residual `1/4`, and that the
second increment pivot is column `2` while the max residual is column
`1`. It does not change the sampler.

`tests/test_wide_incoherent.py` checks that the `m = 2` triangular
prefix inner product is `-(4/17) * (1/8)^2`. It does not change the
sampler.

`tests/test_orthogonal_columns.py` checks that the `2×4` partial
permutation has orthogonal columns, that both scores select `{0, 1}`,
and that the inverse trace `2` is at most `6`. It does not change the
sampler.

`tests/test_zero_coeff_pivot.py` checks that, on the rational `2×3`
frame, column `0` is orthogonal to the other columns and both scores
then select column `2`. It does not change the sampler.

`tests/test_inv_spectral_bound.py` checks that columns `{0, 2}` of the
rational `2×3` frame send `(0, 1)` to a vector of energy `16/25`, which
is at least `1/3` of the input energy. It does not change the sampler.

`tests/test_inv_trace_induction.py` checks that columns `{0, 2}` of the
rational `2×3` frame have Gram inverse trace `1 + 25/16`, which is at
most `k (n - k + 1) = 4`. It does not change the sampler.

`tests/test_inv_trace_growth.py` checks that appending column 2 of the
rational `2×3` frame to column 0 raises the inverse trace from a value
at most `3/2` to `1 + 25/16`, which is at most `4`. It does not change
the sampler.

`tests/test_best_column_increment.py` checks that column 2 of the rational
`2×3` frame, after selecting column 0, has inverse-trace increment `25/16`,
which is at most the comparison `2`. It does not change the sampler.

`tests/test_inv_trace_step.py` checks one rational `2×2` Gram inverse trace
against `1 + 25/9`. It does not change the sampler.

`tests/test_wide_leverage.py` compares explicit triangular and LDL column
energies of the wide family at `m = 2, 3, 4` with `8 m²`. It does not
change the sampler.
