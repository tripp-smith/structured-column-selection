# PaperLib foundations audit

The integration pins PaperLib at `91adefe6461210c45db016e24d90cbff62062886`.
The local signature and transitive Lean axiom report govern each substitution.

| Local foundation | Upstream candidate | Statement comparison |
| --- | --- | --- |
| `det_mul_cauchyBinet` | `Matrix.det_mul_eq_sum_powersetCard_fin` | Both expand the determinant of a rectangular product over an arbitrary commutative ring. The upstream ordered embedding reduces to the same `Finset.orderEmbOfFin` used on both local factors. Empty and rank-deficient cases keep the original quantifiers. |
| `volumeWeights_sum_eq_det_mul_transpose` and `volumeWeights_sum_eq_one` | `Matrix.det_transpose_mul_self_eq_sum_volumeSamplingWeight` | The upstream formulation fixes real scalars and sums over subtype-indexed row sets. The local commutative-ring result already specializes the shared Cauchy–Binet theorem and is used by the inverse-Gram development. |
| `volumeWeightedInvGrams_sum` | `Matrix.sum_trace_adjugate_rowSetSubmatrix` | The upstream identity is scalar and private. The local result retains every entry of the adjugate over a commutative ring. |
| `actual_expected_inv_trace_le` | `Matrix.sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le` | The upstream statement expresses a normalized PMF for full-rank real matrices of positive rank. Compare it in the volume bridge alongside the local full-support equality and zero-mass singular sets. |
| `residualEnergy` and greedy pivot lemmas | `Matrix.IsColPivotedQR` | The factorization predicate compares trailing-column energies and permits ties. Local statements concern the actual residual projector, least-index pivot and specific prefixes. A compatibility proof needs a pivot-order hypothesis. |
| `volumeWeight_cpqr_eq_residual_prod` | `Matrix.IsColPivotedQR.det_gram_colSelect_mul_eq_prod_sq` | The upstream formula uses the diagonal of a supplied QR factorization. A wrapper must first relate that factorization to the repository's selector and its residual energies. |
| Maximum-volume interpolation | `PaperLib.Matrix.exists_linComb_abs_le_one_of_maxVolCols` | Coefficients are quantified over the one basis chosen by `maxVolCols`. A theorem about an arbitrary maximizing basis needs the one-column determinant exchange, including when several bases maximize the volume. |

The Cauchy–Binet bridge replaces the local subset reindexing proof with
a specialization of the upstream theorem. The helper declarations remain
available for callers of the existing library. The original public milestone
and its expected-type consumer still use the same signature.
The substitution removes 48 net lines from the local Lean file.
At the pinned revision, `#print axioms Matrix.det_mul_eq_sum_powersetCard_fin`
reported `propext`, `Classical.choice`, and `Quot.sound`.

[Upstream determinant source](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/LinearAlgebra/Determinant/CauchyBinet.lean)

## Import audits

- The determinantal `LEnsemble` and least-squares `VolumeSampling`
  results use the design `Aᵀ` and enumerate `k` rows. The adapter
  proves agreement with local sorted k-column selection and uses
  the determinant of `A * Aᵀ` as the normalizer. The residual inequality
  covers singular support. Its equality has a full-support premise.
  [Determinantal volume sampling](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/PointProcess/DeterminantalPointProcess/VolumeSampling.lean)
- The matrix `VolumeSampling` module assigns mass to subtype-indexed
  square subsets. Its threshold scales by the full design's least
  singular value. Amplification uses the maximum least singular
  value among independent draws. Both statements retain the
  rank-positivity hypotheses of the pinned source.
  [Matrix volume sampling](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Analysis/Matrix/VolumeSampling.lean)
- The `CompactSVD` theorem identifies the singular values of an
  ordered thin SVD with the operator singular values. The Parseval
  specialization supplies the orthonormal frame, identity right factor
  and diagonal of ones, with the thin dimension identified by rank.
  [Compact SVD](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Analysis/Matrix/CompactSVD.lean)
- The `ColumnSamplingSVD` Gram-error theorem uses independent
  reweighted column indices with replacement. Its Frobenius error
  implies the approximate-frame defect through the audited
  spectral/Frobenius norm comparison. This theorem supplies a panel
  under its own sampling assumptions.
  [Reweighted column sampling](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/NumericalAnalysis/LinearAlgebra/ColumnSamplingSVD.lean)
- `MaxVolumeSubmatrix` applies its interpolation coefficients to the
  columns in the retained panel. The refinement guarantee uses the
  panel rank for cardinality and counts only its unselected columns
  in the factor (1 + k(m-k)).
  [Maximum-volume interpolation](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/LinearAlgebra/Matrix/MaxVolumeSubmatrix.lean)
- `PivotedQR` supplies existence of a greedy QR based on trailing residuals
  factorization on the reduced panel. Its pivot predicate allows ties.
  The pure CPQR comparison uses the repository's actual
  `cpqrSet` and its certified adverse family.
  [Column-pivoted QR](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/NumericalAnalysis/LinearAlgebra/PivotedQR.lean)
