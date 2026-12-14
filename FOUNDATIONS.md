# PaperLib foundations audit

The integration pins PaperLib at `91adefe6461210c45db016e24d90cbff62062886`.
The local signature and transitive Lean axiom report govern each substitution.

| Local foundation | Upstream candidate | Statement comparison |
| --- | --- | --- |
| `det_mul_cauchyBinet` | `Matrix.det_mul_eq_sum_powersetCard_fin` | Both expand the determinant of a rectangular product over an arbitrary commutative ring. The upstream ordered embedding reduces to the same `Finset.orderEmbOfFin` used on both local factors. Empty and rank-deficient cases keep the original quantifiers. |
| `volumeWeights_sum_eq_det_mul_transpose` and `volumeWeights_sum_eq_one` | `Matrix.det_transpose_mul_self_eq_sum_volumeSamplingWeight` | The upstream formulation fixes real scalars and sums over subtype-indexed row sets. The local commutative-ring result already specializes the shared Cauchy–Binet theorem and is used by the inverse-Gram development. |
| `volumeWeightedInvGrams_sum` | `Matrix.sum_trace_adjugate_rowSetSubmatrix` | The upstream identity is public but scalar, real-valued, and restricted to positive dimension. The local result retains every entry of the adjugate over a commutative ring, including dimension zero. |
| `actual_expected_inv_trace_le` | `Matrix.sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le` | The upstream statement expresses a normalized PMF for full-rank real matrices of positive rank. Compare it in the volume bridge alongside the local full-support equality and zero-mass singular sets. |
| `residualEnergy` and greedy pivot lemmas | `Matrix.IsColPivotedQR` | The predicate compares trailing-column energies and permits ties. The compatibility theorem constructs a witness in the local least-index order and identifies every trailing score with the corresponding local residual. Retain the local residual identities used in the construction. |
| `volumeWeight_cpqr_eq_residual_prod` | `Matrix.IsColPivotedQR.det_gram_colSelect_mul_eq_prod_sq` | The upstream formula uses the diagonal of a supplied QR factorization. The same-basis comparison applies to the constructed witness because every prefix agrees. Retain the local product identity for its independent residual formulation. |
| Maximum-volume interpolation | `PaperLib.Matrix.exists_linComb_abs_le_one_of_maxVolCols` | Coefficients are quantified over the one basis chosen by `maxVolCols`. A theorem about an arbitrary maximizing basis needs the one-column determinant exchange, including when several bases maximize the volume. |

The Cauchy–Binet bridge replaces the local subset reindexing proof with
a specialization of the upstream theorem. The helper declarations remain
available for callers of the existing library. The original public milestone
and its expected-type consumer still use the same signature.
The substitution removes 48 net lines from the local Lean file.
At the pinned revision, `#print axioms Matrix.det_mul_eq_sum_powersetCard_fin`
reported `propext`, `Classical.choice`, and `Quot.sound`.

### Foundation declaration audit

The existing public declarations and their quantifiers remain intact. The
following decisions apply individually to the named declarations; grouped
helpers are retained because they are public even where the bridge no longer
needs them.

| Local declarations | Decision and reason |
| --- | --- |
| `colsSubmatrix`, `rowsSubmatrix`, `colsSubmatrix_eq_selectedSquare` | Retain: these define and relate the local sorted-minor interface. |
| `det_mul_eq_sum_det_submatrix_mul_prod`, `fiberSum` | Retain: analogous upstream expansion and fiber results are private, not importable public replacements. |
| `card_image_univ`, `imagePerm`, `imagePerm_spec`, `image_comp_orderEmb` | Retain: public combinatorial helpers with their existing local signatures. |
| `det_mul_cauchyBinet` | Already delegates to the general-ring upstream Cauchy–Binet theorem. |
| `det_mul_cauchyBinet_powersetCard`, `cauchyBinet`, `det_mul_eq_zero_of_rank_deficient` | Retain: these expose the local finset-indexed, alias, and rank-deficient interfaces. |
| `volumeWeight`, `volumeWeight_eq`, `volumeWeight_eq_selectedSquare` | Retain: the local weight is defined for every finset and every commutative ring; the upstream weight is real-valued and subtype-indexed. |
| `volumeWeights_sum_eq_det_mul_transpose` | Retain: the local theorem holds over any commutative ring, unlike the upstream real-valued identity. |
| `volumeWeights_sum_eq_one` | Retain: this orthogonal-row specialization follows directly from the more general local identity. |
| `volumeWeightedInvGram`, `volumeWeightedInvGram_eq`, `complementaryMinor`, `complementaryMinor_eq` | Retain: these define the local all-finset, all-entry algebraic interface. |
| `submatrix_mul`, `submatrix_mul_transpose`, `selectedGram_submatrix_succAbove` | Retain: these public helpers express the local deleted-row matrix equalities. |
| `embedSubset`, `embedSubset_card`, `embedSubset_subset`, `embedSubset_mem_powersetCard`, `orderEmb_embedSubset`, `complementaryMinor_embed`, `colsSubmatrix_comp_orderEmb`, `rowsSubmatrix_transpose_comp` | Retain: these public helpers encode sorted subset embedding and minor compatibility. |
| `det_selectedGram_rowDeleted`, `unembedSubset`, `embed_unembed`, `unembed_embed`, `unembedSubset_card`, `sum_local_minors` | Retain: these public helpers relate the local deleted-row minors and subset reindexing. |
| `card_extensions`, `sum_nested_minors`, `sum_extensions_const` | Retain: these public identities count and rearrange extensions of local subsets. |
| `colsSubmatrix_rowDeleted`, `rowsSubmatrix_rowDeleted_transpose`, `det_rowDeleted_cauchyBinet`, `det_rowDeleted_eq_adjugate_minor`, `adjugate_selectedGram_apply` | Retain: these public identities connect deleted-row minors to each adjugate entry. |
| `volumeWeightedInvGrams_sum_succ_apply`, `volumeWeightedInvGrams_sum_succ`, `volumeWeightedInvGrams_sum_zero`, `volumeWeightedInvGrams_sum`, `inverseGramExpectation` | Retain: the upstream trace theorem does not provide the local matrix equality or its full generality. |

[Upstream determinant source](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/LinearAlgebra/Determinant/CauchyBinet.lean)

## Stopped-panel dependency review

Keep FormalPapers at `91adefe6461210c45db016e24d90cbff62062886` with
Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
At the [reviewed upstream tree](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819),
the [export change](https://github.com/google-deepmind/formal-papers/commit/658b2fbcb57f796710fef90180ea45e5f169d282)
leaves three required module paths unavailable.

| Required import under `PaperLib` | Direct consumers |
|---|---|
| `Analysis.Matrix.VolumeSampling` | `Probability.SigmaMinTail`, `PaperLibBridge.VolumeExpectation` |
| `Probability.PointProcess.DeterminantalPointProcess.VolumeSampling` | `ApproxFrame.VolumeSampling`, `PaperLibBridge.VolumeExpectation` |
| `LinearAlgebra.Matrix.MaxVolumeSubmatrix` | `Hybrid.VolumeQRCP` |

Revisit migration when replacement declarations are available and
the original public type checks pass. Defer a standalone PaperLib
submission. The reviewed [contribution rules](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/CONTRIBUTING.md#L204-L214)
limit independent submissions and describe how maintainers extract
shared foundations. The local proofs reuse the pinned Cauchy–Binet,
adjugate, whitening and proposal results without changing either pin.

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
- `PivotedQR` supplies a greedy QR factorization on the reduced panel
  and a predicate based on trailing-column energies. The predicate allows
  ties. On the orthogonal-row class, the compatibility theorem proves this
  same predicate for the factors built from the repository's ordered
  Gram–Schmidt directions. It specifies the local pivots and leaves the
  unselected suffix free.
  [Column-pivoted QR](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/NumericalAnalysis/LinearAlgebra/PivotedQR.lean)
