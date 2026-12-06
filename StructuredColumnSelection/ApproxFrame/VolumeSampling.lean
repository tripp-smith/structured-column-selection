import StructuredColumnSelection.InverseGramExpectation
import StructuredColumnSelection.VolumeWeights
import StructuredColumnSelection.CSSPBridge
import Mathlib.Analysis.Matrix.Order
import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnSamplingSVD
import StructuredColumnSelection.Probability.SigmaMinTail
import StructuredColumnSelection.PaperLibBridge.VolumeExpectation
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.VolumeSampling

namespace StructuredColumnSelection

open Matrix Finset
open scoped Matrix

section MatrixOrder
open scoped MatrixOrder

/-- The inverse of the row Gram of a square selection, in the ambient
row coordinates. The summation will only use sets of cardinality `k`. -/
noncomputable def selectedRowInvGram {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Finset (Fin n)) : Matrix (Fin k) (Fin k) ℝ :=
  if hJ : J.card = k then
    (colsSubmatrix A J hJ * (colsSubmatrix A J hJ)ᵀ)⁻¹
  else 0

/-- A normalized real finite sum for a full-row-rank matrix. -/
noncomputable def normalizedRowInvExpectation {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
    (volumeWeight A J / (A * Aᵀ).det) • selectedRowInvGram A J

private theorem det_smul_inv_eq_adjugate {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (hG : G.det ≠ 0) : G.det • G⁻¹ = G.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hG, one_smul]

private theorem rowInvTerm_eq_weightedAdjugate {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {J : Finset (Fin n)} (hJ : J.card = k) (hw : volumeWeight A J ≠ 0) :
    volumeWeight A J • selectedRowInvGram A J = volumeWeightedInvGram A J := by
  let B := colsSubmatrix A J hJ
  have hdet : (B * Bᵀ).det = volumeWeight A J := by
    rw [Matrix.det_mul, Matrix.det_transpose, volumeWeight_eq A hJ, pow_two]
  rw [selectedRowInvGram, dite_eq_left hJ, volumeWeightedInvGram_eq A hJ, ← hdet]
  exact det_smul_inv_eq_adjugate _ (hdet.symm ▸ hw)

private theorem weightedAdjugate_nonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {J : Finset (Fin n)} (hJ : J.card = k) : 0 ≤ volumeWeightedInvGram A J := by
  rw [Matrix.nonneg_iff_posSemidef, volumeWeightedInvGram_eq A hJ, Matrix.adjugate_mul_distrib,
    ← Matrix.adjugate_transpose]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (colsSubmatrix A J hJ).adjugate

theorem normalizedRowInvExpectation_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : 0 < (A * Aᵀ).det) :
    normalizedRowInvExpectation A ≤
      ((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ)⁻¹ := by
  unfold normalizedRowInvExpectation
  simp_rw [div_eq_inv_mul, ← smul_smul]
  rw [← smul_sum]
  have hsum : (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      volumeWeight A J • selectedRowInvGram A J) ≤
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeightedInvGram A J := by
    refine Finset.sum_le_sum fun J hj => ?_
    have hJ := (mem_powersetCard.mp hj).2
    by_cases hw : volumeWeight A J = 0
    · simpa [hw] using weightedAdjugate_nonneg A hJ
    · exact (rowInvTerm_eq_weightedAdjugate A hJ hw).le
  calc
    _ ≤ (A * Aᵀ).det⁻¹ •
        (∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeightedInvGram A J) :=
      smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hA.le)
    _ = _ := by
      rw [volumeWeightedInvGrams_sum, smul_comm (A * Aᵀ).det⁻¹, Matrix.inv_def,
        Ring.inverse_eq_inv]

theorem normalizedRowInvExpectation_eq_of_fullSupport {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ)
    (hfull : ∀ J : Finset (Fin n), J.card = k → volumeWeight A J ≠ 0) :
    normalizedRowInvExpectation A =
      ((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ)⁻¹ := by
  unfold normalizedRowInvExpectation
  simp_rw [div_eq_inv_mul, ← smul_smul]
  rw [← smul_sum]
  have hsum : (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      volumeWeight A J • selectedRowInvGram A J) =
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeightedInvGram A J := by
    refine Finset.sum_congr rfl fun J hj => ?_
    have hJ := (mem_powersetCard.mp hj).2
    exact rowInvTerm_eq_weightedAdjugate A hJ (hfull J hJ)
  rw [hsum, volumeWeightedInvGrams_sum, smul_comm (A * Aᵀ).det⁻¹, Matrix.inv_def,
    Ring.inverse_eq_inv]

end MatrixOrder

/-- Scalar extension commutes with each exact weighted adjugate entry, even
when the selected Gram is singular. -/
theorem map_volumeWeightedInvGram {R S : Type*} [CommRing R] [CommRing S]
    {k n : ℕ} (f : R →+* S) (A : Matrix (Fin k) (Fin n) R)
    (J : Finset (Fin n)) :
    (volumeWeightedInvGram A J).map f = volumeWeightedInvGram (A.map f) J := by
  by_cases hJ : J.card = k
  · rw [volumeWeightedInvGram_eq A hJ, volumeWeightedInvGram_eq (A.map f) hJ]
    change f.mapMatrix _ = _
    rw [f.map_adjugate]
    congr 1
    exact Matrix.map_mul
  · simp [volumeWeightedInvGram, hJ]

/-- The missing part of the entrywise DPP inverse-Gram expectation is exactly
the normalized sum of adjugates of the singular selected Grams. -/
theorem paperlib_dpp_invGram_add_singular_eq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : Aᵀ.rank = k) :
    (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      (PaperLib.ProbabilityTheory.volumeSamplingPMF A k
        (by rw [← Matrix.rank_transpose A, hA]) J).toReal • selectedRowInvGram A J) +
    (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      if volumeWeight A J = 0 then (A * Aᵀ).det⁻¹ • volumeWeightedInvGram A J else 0) =
    ((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ)⁻¹ := by
  classical
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
          (A * Aᵀ).det⁻¹ • volumeWeightedInvGram A J := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [paperlib_dpp_volume_mass A hA J]
      by_cases hw : volumeWeight A J = 0
      · simp [hw]
      · rw [ite_eq_right hw, add_zero, div_eq_inv_mul, ← smul_smul,
          rowInvTerm_eq_weightedAdjugate A (mem_powersetCard.mp hJ).2 hw]
    _ = _ := by
      rw [← smul_sum, volumeWeightedInvGrams_sum, smul_comm (A * Aᵀ).det⁻¹,
        Matrix.inv_def, Ring.inverse_eq_inv]

section Spectral
open scoped Matrix.Norms.L2Operator

/-- The Gram defect in the spectral norm of a row frame. -/
def ApproxOrthogonalRows {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (ε : ℝ) : Prop :=
  spectralNorm (A * Aᵀ - 1) ≤ ε

set_option maxHeartbeats 1200000 in
theorem inverseGram_perturbation {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) (hG : G.det ≠ 0)
    {ε : ℝ} (hε : ε < 1) (hclose : spectralNorm (G - 1) ≤ ε) :
    spectralNorm (G⁻¹ - 1) ≤ ε / (1 - ε) := by
  have hsplit : G⁻¹ - 1 = G⁻¹ * (1 - G) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul G hG.isUnit]
  have hneg : spectralNorm (1 - G) = spectralNorm (G - 1) := by
    unfold spectralNorm
    exact norm_sub_rev _ _
  have hnonneg : 0 ≤ spectralNorm G⁻¹ := norm_nonneg _
  have hdiff : spectralNorm (G⁻¹ - 1) ≤ spectralNorm G⁻¹ * ε := by
    rw [hsplit]
    exact (spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hneg.symm ▸ hclose) hnonneg)
  have hon : spectralNorm (1 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 :=
    spectralNorm_isometry_le _ (by simp)
  have hinv : spectralNorm G⁻¹ ≤ spectralNorm (G⁻¹ - 1) + 1 := by
    have hs : G⁻¹ - 1 - -(1 : Matrix (Fin k) (Fin k) ℝ) = G⁻¹ := by simp
    have hm : spectralNorm (-(1 : Matrix (Fin k) (Fin k) ℝ)) ≤ 1 := by
      unfold spectralNorm at hon ⊢
      simpa only [norm_neg] using hon
    calc
      spectralNorm G⁻¹ = spectralNorm (G⁻¹ - 1 - -(1 : Matrix (Fin k) (Fin k) ℝ)) :=
        congrArg spectralNorm hs.symm
      _ ≤ spectralNorm (G⁻¹ - 1) + spectralNorm (-(1 : Matrix (Fin k) (Fin k) ℝ)) :=
        spectralNorm_sub_le _ _
      _ ≤ spectralNorm (G⁻¹ - 1) + 1 := add_le_add le_rfl hm
  have he : 0 ≤ ε := (show 0 ≤ spectralNorm (G - 1) from norm_nonneg _).trans hclose
  rw [le_div_iff₀ (sub_pos.mpr hε)]
  have hh := mul_le_mul_of_nonneg_right hinv he
  linarith

theorem normalizedRowInvExpectation_perturbation_of_fullSupport {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : (A * Aᵀ).det ≠ 0)
    (hfull : ∀ J : Finset (Fin n), J.card = k → volumeWeight A J ≠ 0)
    {ε : ℝ} (hε : ε < 1) (hclose : ApproxOrthogonalRows A ε) :
    spectralNorm (normalizedRowInvExpectation A -
      ((n + 1 - k : ℕ) : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤
        ((n + 1 - k : ℕ) : ℝ) * (ε / (1 - ε)) := by
  rw [normalizedRowInvExpectation_eq_of_fullSupport A hfull, ← smul_sub]
  unfold spectralNorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (inverseGram_perturbation _ hA hε hclose)
    (Nat.cast_nonneg _)

/-- Adding the singular-support correction recovers an expectation whose
distance from the Parseval reference is controlled by the Gram defect. -/
theorem normalizedRowInvExpectation_perturbation_with_defect {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : Aᵀ.rank = k)
    (hA : (A * Aᵀ).det ≠ 0) {ε : ℝ} (hε : ε < 1)
    (hclose : ApproxOrthogonalRows A ε) :
    spectralNorm (normalizedRowInvExpectation A +
      (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
        if volumeWeight A J = 0 then (A * Aᵀ).det⁻¹ • volumeWeightedInvGram A J else 0) -
      ((n + 1 - k : ℕ) : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤
        ((n + 1 - k : ℕ) : ℝ) * (ε / (1 - ε)) := by
  have h := paperlib_dpp_invGram_add_singular_eq A hr
  simp_rw [paperlib_dpp_volume_mass A hr] at h
  change normalizedRowInvExpectation A + _ = _ at h
  rw [h, ← smul_sub]
  unfold spectralNorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (inverseGram_perturbation _ hA hε hclose)
    (Nat.cast_nonneg _)

/-- Column-frame form of the same Gram defect. -/
def ApproxOrthogonalColumns {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (ε : ℝ) : Prop :=
  ApproxOrthogonalRows Xᵀ ε

/-- A scale-invariant condition number bound for a positive-rank row frame. -/
def WellConditionedRows {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (κ : ℝ) : Prop :=
  1 ≤ k ∧ 0 < Aᵀ.singularValue (k - 1) ∧ Aᵀ.singularValue 0 ≤ κ * Aᵀ.singularValue (k - 1)

def WellConditionedColumns {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (κ : ℝ) : Prop :=
  WellConditionedRows Xᵀ κ

/-- A Gram error at most `ε` gives a lower bound on the least singular value. -/
theorem approxFrame_sigmaMin_ge {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hk : 1 ≤ k) {ε : ℝ} (he : ε < 1) (hA : ApproxOrthogonalRows A ε) :
    Real.sqrt (1 - ε) ≤ Aᵀ.singularValue (k - 1) := by
  let X := Aᵀ
  let G := Xᵀ * X
  let s := X.singularValue (k - 1)
  let M := X.toEuclideanLin
  have hi : k - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hEigen := M.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
  obtain ⟨v, hv⟩ := hEigen.exists_hasEigenvector
  have hGLin : G.toEuclideanLin = LinearMap.adjoint M ∘ₗ M := by
    dsimp only [G, M]
    rw [← real_conjTranspose, Matrix.toLpLin_mul_same,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hEq : (G - 1).toEuclideanLin v = (s ^ 2 - 1) • v := by
    rw [map_sub, LinearMap.sub_apply, hGLin, hv.apply_eq_smul]
    have hOne : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin v = v := by
      simp only [Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hOne, sub_smul, one_smul]
    rfl
  have hNorm : ‖(G - 1).toEuclideanLin v‖ ≤ spectralNorm (G - 1) * ‖v‖ := by
    unfold spectralNorm
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    exact ((G - 1).toEuclideanLin.toContinuousLinearMap).le_opNorm v
  have hGram : spectralNorm (G - 1) ≤ ε := by
    simpa only [G, X, Matrix.transpose_transpose] using (show spectralNorm (A * Aᵀ - 1) ≤ ε from hA)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  rw [hEq, norm_smul, Real.norm_eq_abs] at hNorm
  have hAbs : |s ^ 2 - 1| ≤ ε :=
    le_of_mul_le_mul_right (hNorm.trans (mul_le_mul_of_nonneg_right hGram hvpos.le)) hvpos
  have hs : 0 ≤ s := Matrix.singularValue_nonneg _ _
  have hsSq : 1 - ε ≤ s ^ 2 := by
    linarith only [(abs_le.mp hAbs).1]
  change Real.sqrt (1 - ε) ≤ s
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hs).mp (by
    rw [Real.sq_sqrt (sub_nonneg.mpr he.le)]
    exact hsSq)

theorem wellConditionedRows_rank_eq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {κ : ℝ} (hA : WellConditionedRows A κ) :
    A.rank = k := by
  have hr := (Matrix.singularValue_pos_iff Aᵀ (k - 1)).1 hA.2.1
  rw [Matrix.rank_transpose] at hr
  have hu : A.rank ≤ k := by
    simpa only [Fintype.card_fin] using A.rank_le_card_height
  have hk := hA.1
  omega

open MeasureTheory in
/-- The least-squares residual bound under volume selection of a full-rank
conditioned frame. The volume law uses the row design `Aᵀ`. -/
theorem conditionedFrame_volume_residual_le {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {κ : ℝ} (hA : WellConditionedRows A κ)
    (y : Fin n → ℝ) :
    let μ := PaperLib.ProbabilityTheory.volumeSamplingMeasure A k (wellConditionedRows_rank_eq A hA).ge
    (∫ J, ‖WithLp.toLp 2 (Aᵀ *ᵥ PaperLib.Matrix.volSampleLS Aᵀ y J - y)‖ ^ 2 ∂μ) ≤
      ((k : ℝ) + 1) * ‖WithLp.toLp 2 ((1 - Aᵀ * Aᵀ.pinv) *ᵥ y)‖ ^ 2 := by
  intro μ
  have hRank : Aᵀ.rank = Fintype.card (Fin k) := by
    rw [Matrix.rank_transpose, Fintype.card_fin, wellConditionedRows_rank_eq A hA]
  simpa only [μ, Matrix.transpose_transpose, Fintype.card_fin] using
    PaperLib.ProbabilityTheory.integral_norm_sq_mulVec_volSampleLS_sub_le hRank y

open MeasureTheory in
theorem approxFrame_volume_good_mass {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hk : 1 ≤ k) {ε δ : ℝ} (he : ε < 1) (hA : ApproxOrthogonalRows A ε) (hδ : 0 < δ) :
    let hp := (Real.sqrt_pos.2 (sub_pos.2 he)).trans_le (approxFrame_sigmaMin_ge A hk he hA)
    let hdet := Matrix.det_transpose_mul_self_pos_of_singularValue_min_pos hk hp
    let t := Real.sqrt (1 - ε) * Real.sqrt (δ / ((k : ℝ) * ((n : ℝ) - k + 1)))
    1 - δ ≤ (Aᵀ.volumeSamplingPMF hdet).toMeasure.real
      {S | t ≤ (Aᵀ.rowSetSubmatrix S).singularValue (k - 1)} := by
  intro hp hdet t
  have h := sigmaMin_volume_good_mass hk hp hδ
  refine h.trans (measureReal_mono ?_)
  intro S hS
  exact (mul_le_mul_of_nonneg_right (approxFrame_sigmaMin_ge A hk he hA) (Real.sqrt_nonneg _)).trans hS

open MeasureTheory in
theorem conditionedFrame_volume_good_mass {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {κ δ : ℝ} (hκ : 0 < κ) (hA : WellConditionedRows A κ) (hδ : 0 < δ) :
    let hdet := Matrix.det_transpose_mul_self_pos_of_singularValue_min_pos hA.1 hA.2.1
    let t := Aᵀ.singularValue 0 / κ * Real.sqrt (δ / ((k : ℝ) * ((n : ℝ) - k + 1)))
    1 - δ ≤ (Aᵀ.volumeSamplingPMF hdet).toMeasure.real
      {S | t ≤ (Aᵀ.rowSetSubmatrix S).singularValue (k - 1)} := by
  intro hdet t
  have h := sigmaMin_volume_good_mass hA.1 hA.2.1 hδ
  have hscale : Aᵀ.singularValue 0 / κ ≤ Aᵀ.singularValue (k - 1) := by
    rw [div_le_iff₀ hκ, mul_comm]
    exact hA.2.2
  refine h.trans (measureReal_mono ?_)
  intro S hS
  exact (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)).trans hS

end Spectral

open scoped Matrix.Norms.Frobenius in
/-- The with-replacement, reweighted column-sampling law can supply an
approximately orthonormal panel for subsequent volume selection. -/
theorem exists_approxFrame_colSample {k n c : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (hc : 0 < c) {p : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, p j = 1)
    {β : ℝ} (hβ : 0 < β)
    (hlen : ∀ j, β * (∑ i, A i j ^ 2) ≤ p j * ‖A‖ ^ 2) :
    ∃ idx : Fin c → Fin n, ApproxOrthogonalRows (Matrix.colSampleMatrix A p idx)
      (‖A‖ ^ 2 / Real.sqrt (β * (c : ℝ))) := by
  obtain ⟨idx, herr⟩ := Matrix.exists_colSampleMatrix_gram_err_le_of_length_sq hc A hp hsum hβ hlen
  let C := Matrix.colSampleMatrix A p idx
  refine ⟨idx, ?_⟩
  change spectralNorm (C * Cᵀ - 1) ≤ _
  have hF := Matrix.spectralNorm_le_frobenius_norm (A * Aᵀ - C * Cᵀ)
  have hnorm : spectralNorm (C * Cᵀ - 1) = Matrix.spectralNorm (A * Aᵀ - C * Cᵀ) := by
    change Matrix.spectralNorm (C * Cᵀ - 1) = _
    rw [show A * Aᵀ = 1 from hA, Matrix.spectralNorm_sub_rev]
  rw [hnorm]
  exact hF.trans herr

end StructuredColumnSelection
