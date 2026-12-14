# Stopped volume sampling with certified column exchanges

*Research draft · December 2026*

## Abstract

A volume sampler can stop with more columns than it needs. This gives a
deterministic refiner a choice of bases. We quantify what that choice costs
in a worst-case guarantee. A sum over singular panels gives the exact gap
in the inverse-Gram expectation. Subtracting the identity before applying
Markov's inequality gives a panel threshold that reaches one at full width.
An interpolation certificate transfers it to the returned basis, with
separate terms for sampling and refinement failure. The product of the
two conditioning factors cannot improve on both endpoint widths. A small
reproducible comparison illustrates why the width may still matter in practice.

## 1. A missing term in the inverse expectation

Let $A$ be a real $k$ by $n$ matrix of full row rank. Write
$G=AA^T$, $G_H=A_H A_H^T$, $k\le m\le n$, and $q=\binom{n-k}{m-k}$.
All sums over $H$ below use labelled sets of size $m$. The ideal stopped
reverse-volume process assigns mass

$$
p_H=\frac{\det G_H}{q\det G}.
$$

Define the correction $D_m=q^{-1}\sum_{H:\det G_H=0}\operatorname{adj}(G_H)$.
Then $D_m\succeq0$ and

$$
\sum_{H:p_H>0} p_H G_H^{-1} + \frac{D_m}{\det G}
= \frac{n-k+1}{m-k+1}G^{-1}.
$$

**Proof.** Expand each determinant by Cauchy–Binet. Each square minor
appears in exactly $q$ panels, so the masses sum to one. The same count
applies entry by entry to the square adjugate identity

$$
\sum_{J\subseteq H,\ |J|=k}\operatorname{adj}(A_J A_J^T)
=(m-k+1)\operatorname{adj}(G_H).
$$

Each summand is a Gram matrix of an adjugate. Thus the right side is
positive semidefinite even for singular panels. Sum over $H$ and apply
the same identity to the full matrix. On invertible panels substitute
$\operatorname{adj}(G_H)=\det(G_H)G_H^{-1}$. The other panels contribute
exactly $D_m$ after division by $q$.

For example, take rows $(3/5,4/5,0,0)$ and $(0,0,1,0)$ at $m=3$.
The actual expectation is $\operatorname{diag}(3/2,1)$ and
$D_3=\operatorname{diag}(0,1/2)$. Dropping the correction gives a false
equality. Full support suffices for equality. More generally the correction
vanishes whenever every singular panel has rank at most $k-2$.

[Dereziński and Warmuth, Theorem 6](https://www.jmlr.org/papers/volume19/17-781/17-781.pdf#page=10)
give the inverse expectation in general position and a semidefinite bound
in general. We use this as prior work. The explicit correction here keeps
track of what happens at zero mass in the formal proof.

## 2. Conditioning after sampling and refinement

Suppose $AA^T=I$. On the support, $0\prec G_H\preceq I$, hence
$G_H^{-1}-I\succeq0$. Its expected trace is at most $k(n-m)/(m-k+1)$
by Section 1. For $\delta>0$ define

$$
T_m=1+\frac{k(n-m)}{(m-k+1)\delta}.
$$

The largest eigenvalue of the excess matrix is at most its trace. Markov's
inequality gives $\|y\|^2\le T_m\|A_H^T y\|^2$ for every $y$ on panels
of total mass at least $1-\delta$. If the mean is zero, every positive-mass
panel has zero excess. In particular $T_n=1$.

A refiner returns either failure or a size-$k$ subset $J\subseteq H$.
Assume it certifies $A_j=A_J c_j$ with $\|c_j\|_\infty\le f$ for every
panel column, where $f\ge1$. Each of the $m-k$ omitted columns contributes
at most $kf^2\|A_J^T y\|^2$ by Cauchy–Schwarz. Consequently

$$
\|y\|^2\le T_m\big(1+k(m-k)f^2\big)\|A_J^T y\|^2
\qquad\text{for all }y.
$$

Write $\beta$ for the **uncapped** panel mass where the refiner fails.
Under the ideal reverse sampler with $B$ proposals the mass of successful
outputs satisfying this inequality is at least
$1-\delta-\beta-2(n-m)/(B+1)$. This uses the project's
[proposal bound](RESEARCH.md#stopped-volume-proposal-budget). The lower
bound can be vacuous. It counts failed attempts, so it is an unconditional
guarantee. The reciprocal square root of the energy factor lower-bounds
the smallest singular value for positive rank.

**Width tradeoff.** Put $u=m-k$, $d=n-k$, $a=kf^2$ and $b=k/\delta$.
For $k\ge1$ the difference between the combined factor and the line
joining the two endpoint values is

$$
(1+au)\left(1+\frac{b(d-u)}{1+u}\right)-
\big(1+b(d-u)+au\big)=\frac{b(a-1)u(d-u)}{1+u}\ge0.
$$

An interior width cannot beat both endpoints on this guarantee alone.
The failure terms, cost and actual returned conditioning can change with
width. The argument makes no comparison of those quantities.

## 3. Strict exchanges and finite budgets

Start with any invertible basis in the panel. If $|(A_J^{-1}A_j)_i|>f$,
replace slot $i$ by $j$. Cramer's rule multiplies the absolute determinant
by this coefficient's magnitude. Sorting can only change the sign. Hence
the unordered basis never repeats and at most $\binom{m}{k}-1$ exchanges
are possible. A final solve checks for violations even when the last
allowed swap was used. If exhaustion is the only possible failure after
a valid start, a cap at least this large makes $\beta=0$.

For $f>1$ and $s$ accepted swaps, initial and final absolute determinants
$V_0,V_s$ give $s\le\log(V_s/V_0)/\log f$. Any known upper bound on $V_s$
can replace it. Equality at the coefficient threshold requires no swap.
These bounds concern accepted exchanges. They do not establish polynomial
bit complexity, or certify the Python pseudorandom generator.

## 4. Returning to raw coordinates

For any invertible $W$, every retained determinant for $WA$ scales by
$\det(W)^2$. Thus its normalized panel law equals that of $A$. Choose $W$
so $WA$ has orthonormal rows. If $\|A^Tx\|^2\ge \alpha\|x\|^2$ for
$\alpha>0$, write $x=W^Tz$. Then $\|z\|^2=\|A^Tx\|^2$.
The ideal panel and refined bounds for the original columns follow with
$T_m/\alpha$ in place of $T_m$. Interpolation is coordinate invariant.
CPQR may change order under whitening. The formal transfer uses only the
certificate on the original columns. The executable sampler still requires
exact Parseval input.

## 5. A finite comparison

Run `python3 -m experiments.panel_comparison` from the repository root.
The [configuration](experiments/config/panel_comparison.json) fixes the
fixtures, four seeds, 24 bisections, four basis draws and four swaps.
The [recorded results](experiments/panel_comparison_seed12014.json)
come from clean source revision `15099f033d2f09c7ec5602ba9bf382abb37fde9b`.
Two fresh CPython 3.12.12 processes running
`python3.12 -m experiments.panel_comparison --canonical` at that revision
produced identical bytes (SHA-256
`5bab0985d4971dcee7b5e3904f12944f580ab54b516af45fd9c96ffa37eb7f88`).
A later run records its own revision. Compare the `frames` field when
replaying on a different checkout.

The table shows the first seed (12014). Values approximate
$\|A_J^{-1}\|_2^2$ on the original scale. Smaller is better. The two
hybrid columns use $f=1$.

| Frame | CPQR | BS / FDVS | Single | Best of four | Width 2k | Full width |
|---|---:|---:|---:|---:|---:|---:|
| 3 × 8 adverse | 19.1013 | 4.2375 | 4.2376 | 4.2376 | 4.2376 | 4.2123 |
| Same frame × 1.1 | 15.7862 | 3.5020 | 3.5022 | 3.5022 | 3.5022 | 3.4812 |
| Repeated axes | 4 | 4 | 4 | 4 | 4 | 4 |
| Singular support | 1.5625 | 1.5625 | 1.5625 | 1.5625 | 1.5625 | 1.5625 |
| 4 × 8196 wide | 231.05 | 231.05 | 2088.26 | 2088.26 | 2088.26 | 231.05 |

On the adverse frame, relaxing the width-six threshold to $11/10$ reduced
the accepted swaps from two to one and worsened the score from 4.2376 to
4.2489. On the wide frame the width-eight panel contained only completion
groups. Local swaps could not recover missing columns. All 135 recorded
rows returned a basis. Repeated deterministic outputs and shared draws
make those rows dependent. The scaled fixture is a scale check. These
observations cannot justify a universally preferred width or an adaptive
stopping rule.

**Controls and reproducibility.** The Bischof–Stewart increment follows
[Damle, equation 2.4](https://arxiv.org/pdf/2607.13532#page=6).
Forward derandomized volume sampling evaluates the inverse trace of each
candidate prefix directly in the square Parseval setting. The agreement
of the two objectives is expected from
[Kozyrev and Osinsky, Remark 3](https://arxiv.org/pdf/2610.08576#page=30).
The code independently checks their pivot orders and counts them as a
single comparator. Ties use the least index. Gaps compare distinct groups.

Each group stores a direction, squared scale and multiplicity. Enumeration
weights group bases by their number of labelled realizations. A draw
followed by uniform padding has the stopped law by Section 1. The hybrid
and single draw share that first basis. The full-width version needs no
draw. A proposal in this experiment counts an enumerated basis draw. It
cannot be substituted for a reverse-deletion proposal in Section 2. Work
counts exclude enumeration and factorization costs.

Rational solves yield inverse Frobenius norm squared. Bisection tests
positive definiteness of $tG_J-I$ with exact LDLᵀ. Amplification reports
an unresolved ranking if distinct leading candidates cannot be separated.
The [tests](tests/test_panel_comparison.py) cross-check with determinant
minors, independently of the bisection test. The
[deletion-path check](tests/test_panel_expectation.py) separately verifies
the matrix correction across every width of small full-rank frames.

## 6. Formal scope and open questions

The public declarations are in [Theorems.lean](StructuredColumnSelection/Theorems.lean).
The proofs are divided into [expectations](StructuredColumnSelection/Hybrid/PanelExpectation.lean),
[tail and refinement](StructuredColumnSelection/Hybrid/PanelTail.lean),
[exchanges](StructuredColumnSelection/Hybrid/Exchange.lean) and
[coordinate transfer](StructuredColumnSelection/Hybrid/ConditionedPanel.lean).
The comparison is computational evidence. The existing
[wide family](RESEARCH.md#original-spec-obligation-ledger) refutes a
universal joint polynomial guarantee for ordinary CPQR. A useful next
question is whether an observable, panel-specific interpolation norm can
replace the entrywise worst-case factor while controlling the probability
cost of selecting a width from observed data.
