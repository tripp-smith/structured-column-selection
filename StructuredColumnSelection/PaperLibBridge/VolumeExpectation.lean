import StructuredColumnSelection.ActualInverseExpectation
import StructuredColumnSelection.CSSPBridge
import PaperLib.Analysis.Matrix.VolumeSampling
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.VolumeSampling

namespace StructuredColumnSelection

open Matrix Finset MeasureTheory
open scoped Matrix

theorem paperlib_rowSetSubmatrix_transpose {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Finset (Fin n)) (hJ : J.card = k) :
    Aᵀ.rowSetSubmatrix ⟨J, hJ⟩ = (colsSubmatrix A J hJ)ᵀ := rfl

theorem paperlib_matrix_volume_mass {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hdet : 0 < (Aᵀᵀ * Aᵀ).det) (J : Finset (Fin n)) (hJ : J.card = k) :
    (Aᵀ.volumeSamplingPMF hdet ⟨J, hJ⟩).toReal = volumeWeight A J / (A * Aᵀ).det := by
  rw [Matrix.volumeSamplingPMF_apply, ENNReal.toReal_ofReal]
  · rw [Matrix.volumeSamplingWeight_def, paperlib_rowSetSubmatrix_transpose, Matrix.det_transpose,
      volumeWeight_eq A hJ, transpose_transpose]
  · exact div_nonneg (Matrix.volumeSamplingWeight_nonneg _ _) hdet.le

theorem paperlib_dpp_volume_mass {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : Aᵀ.rank = k) (J : Finset (Fin n)) :
    (PaperLib.ProbabilityTheory.volumeSamplingPMF A k
      (by rw [← Matrix.rank_transpose A, hA]) J).toReal =
      volumeWeight A J / (A * Aᵀ).det := by
  by_cases hJ : J.card = k
  · let e : Fin k ≃ J := (J.orderIsoOfFin hJ).toEquiv
    have h := PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_transpose_of_rank_eq
      (X := Aᵀ) (by simpa using hA) J e
    rw [volumeWeight_eq A hJ, ← Matrix.det_transpose (colsSubmatrix A J hJ)]
    have hsub : Aᵀ.submatrix (Subtype.val ∘ e) id = (colsSubmatrix A J hJ)ᵀ := by
      ext i j
      simp [e, colsSubmatrix, Matrix.submatrix_apply, ← coe_orderIsoOfFin_apply]
    simpa only [hsub, transpose_transpose, Fintype.card_fin] using h
  · simp [PaperLib.ProbabilityTheory.toReal_volumeSamplingPMF_apply, volumeWeight, hJ]

/-- With an orthonormal design, the squared Frobenius residual of solving
all coordinate responses on a nonsingular square row selection has an
additive correction depending only on the two dimensions. -/
theorem volume_basis_residual_energy {k n : ℕ}
    (X E : Matrix (Fin n) (Fin k) ℝ)
    (hX : Xᵀ * X = 1) (hE : Eᵀ * E = 1)
    (hB : (Eᵀ * X).det ≠ 0) :
    let B := Eᵀ * X
    let U := X * B⁻¹ * Eᵀ - 1
    (Uᵀ * U).trace = ((Bᵀ * B)⁻¹).trace + n - 2 * (k : ℝ) := by
  dsimp only
  let B := Eᵀ * X
  let P := X * B⁻¹ * Eᵀ
  change ((P - 1)ᵀ * (P - 1)).trace = ((Bᵀ * B)⁻¹).trace + n - 2 * (k : ℝ)
  have htrace : P.trace = (k : ℝ) := by
    change (X * B⁻¹ * Eᵀ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    change (B * B⁻¹).trace = _
    rw [Matrix.mul_nonsing_inv _ hB.isUnit, Matrix.trace_one, Fintype.card_fin]
  have henergy : (Pᵀ * P).trace = ((Bᵀ * B)⁻¹).trace := by
    change (((X * B⁻¹ * Eᵀ)ᵀ) * (X * B⁻¹ * Eᵀ)).trace = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hp : E * (B⁻¹ᵀ * Xᵀ) * (X * B⁻¹ * Eᵀ) =
        (E * (B⁻¹ᵀ * (Xᵀ * X) * B⁻¹)) * Eᵀ := by simp only [Matrix.mul_assoc]
    rw [hp, hX, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul,
      Matrix.trace_mul_comm, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_transpose, htrace, henergy, Matrix.trace_one,
    Fintype.card_fin]
  ring

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_sq_eq_trace {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖B‖ ^ 2 = (Bᵀ * B).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, pow_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
theorem paperlib_basis_residual_energy {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (J : Finset (Fin n)) (hJ : J.card = k)
    (hB : (colsSubmatrix A J hJ).det ≠ 0) :
    ‖Aᵀ * PaperLib.Matrix.volSampleLSMatrix Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ) J - 1‖ ^ 2 =
      ((colsSubmatrix A J hJ * (colsSubmatrix A J hJ)ᵀ)⁻¹).trace + n - 2 * (k : ℝ) := by
  let e : Fin k ≃ J := (J.orderIsoOfFin hJ).toEquiv
  let E := colEmbed (J.orderEmbOfFin hJ).toEmbedding
  have hsub : Aᵀ.submatrix (Subtype.val ∘ e) id = (colsSubmatrix A J hJ)ᵀ := by
    ext i j
    simp [e, colsSubmatrix, Matrix.submatrix_apply, ← coe_orderIsoOfFin_apply]
  have hunit : IsUnit (Aᵀ.submatrix (Subtype.val ∘ e) id) := by
    rw [Matrix.isUnit_iff_isUnit_det, hsub, Matrix.det_transpose]
    exact hB.isUnit
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Subtype.val ∘ e) id = Eᵀ := by
    ext i j
    simp [E, e, colEmbed, Matrix.submatrix_apply, ← coe_orderIsoOfFin_apply,
      Matrix.one_apply, eq_comm]
    split_ifs <;> simp_all
  have hselect : Eᵀ * Aᵀ = (colsSubmatrix A J hJ)ᵀ := by
    rw [← Matrix.transpose_mul]
    congr 1
    ext i j
    simpa [E, colsSubmatrix] using colEmbed_mul_apply A (J.orderEmbOfFin hJ).toEmbedding i j
  have horth : (Aᵀ)ᵀ * Aᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using (show A * Aᵀ = 1 from hA)
  have he := volume_basis_residual_energy Aᵀ E horth
    (colEmbed_orth (J.orderEmbOfFin hJ).toEmbedding) (by rw [hselect, Matrix.det_transpose]; exact hB)
  simp only [hselect, Matrix.transpose_transpose] at he
  rw [PaperLib.Matrix.volSampleLSMatrix_eq_inv_mul Aᵀ _ J e hunit,
    hsub, hid, ← Matrix.mul_assoc, frobenius_sq_eq_trace]
  exact he

/-- Inverse row-Gram trace in the fixed frame coordinates. -/
noncomputable def volumeBasisInvTrace {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Finset (Fin n)) : ℝ :=
  if hJ : J.card = k then ((colsSubmatrix A J hJ * (colsSubmatrix A J hJ)ᵀ)⁻¹).trace else 0

theorem paperlib_frame_rank {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) : Aᵀ.rank = k := by
  rw [← Matrix.rank_transpose_mul_self Aᵀ, Matrix.transpose_transpose,
    show A * Aᵀ = 1 from hA, Matrix.rank_one, Fintype.card_fin]

open scoped Matrix.Norms.Frobenius in
theorem paperlib_volume_residual_expectation {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    let μ := PaperLib.ProbabilityTheory.volumeSamplingMeasure A k
      (by rw [← Matrix.rank_transpose A, paperlib_frame_rank A hA])
    (∫ S, ‖Aᵀ * PaperLib.Matrix.volSampleLSMatrix Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ) S - 1‖ ^ 2 ∂μ) =
      (∑ J : Finset (Fin n), volumeWeight A J * volumeBasisInvTrace A J) +
        ((n : ℝ) - 2 * (k : ℝ)) := by
  classical
  intro μ
  have hnormal : (∑ J : Finset (Fin n), volumeWeight A J) = 1 := by
    rw [← volumeWeights_sum_eq_one A hA]
    refine (Finset.sum_subset (subset_univ _) ?_).symm
    intro J _ hJ
    have hb : J.card ≠ k := fun heq => hJ (mem_powersetCard.mpr ⟨subset_univ _, heq⟩)
    simp [volumeWeight, hb]
  have hsum (J : Finset (Fin n)) :
      volumeWeight A J *
        ‖Aᵀ * PaperLib.Matrix.volSampleLSMatrix Aᵀ (1 : Matrix (Fin n) (Fin n) ℝ) J - 1‖ ^ 2 =
      volumeWeight A J * (volumeBasisInvTrace A J + ((n : ℝ) - 2 * (k : ℝ))) := by
    by_cases hw : volumeWeight A J = 0
    · simp [hw]
    have hJ : J.card = k := by
      by_contra hn
      exact hw (by simp [volumeWeight, hn])
    have hB : (colsSubmatrix A J hJ).det ≠ 0 := by
      intro hz
      exact hw (by rw [volumeWeight_eq A hJ, hz, zero_pow (by decide)])
    rw [paperlib_basis_residual_energy A hA J hJ hB, volumeBasisInvTrace, dite_eq_left hJ]
    ring
  simp only [μ, PaperLib.ProbabilityTheory.volumeSamplingMeasure_def, PMF.integral_eq_sum,
    smul_eq_mul, paperlib_dpp_volume_mass _ (paperlib_frame_rank A hA),
    show A * Aᵀ = 1 from hA, Matrix.det_one, div_one]
  rw [Finset.sum_congr rfl (fun J _ => hsum J)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hnormal, one_mul]

open scoped Matrix.Norms.Frobenius in
private theorem frame_projection_residual_sq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ‖(1 - Aᵀ * Aᵀ.pinv) * (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = (n : ℝ) - k := by
  have hgram : A * Aᵀ = 1 := hA
  have hr : Aᵀ.rank = Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin] using paperlib_frame_rank A hA
  have hpinv : Aᵀ.pinv = A := by
    have h := Matrix.pinv_eq_of_mulVec_injective
      ((Matrix.rank_eq_card_iff_mulVec_injective Aᵀ).mp hr)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      hgram, inv_one, Matrix.one_mul] using h
  rw [hpinv, Matrix.mul_one, frobenius_sq_eq_trace]
  let P := Aᵀ * A
  have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPP : P * P = P := by
    change (Aᵀ * A) * (Aᵀ * A) = _
    calc
      _ = Aᵀ * (A * Aᵀ) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgram, Matrix.mul_one]
  have hPtr : P.trace = (k : ℝ) := by
    change (Aᵀ * A).trace = _
    rw [Matrix.trace_mul_comm, hgram, Matrix.trace_one, Fintype.card_fin]
  change ((1 - P)ᵀ * (1 - P)).trace = _
  rw [Matrix.transpose_sub, Matrix.transpose_one, hPT, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hPtr]

open scoped Matrix.Norms.Frobenius in
theorem paperlib_volume_inv_trace_le {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∑ J : Finset (Fin n), volumeWeight A J * volumeBasisInvTrace A J ≤
      (k : ℝ) * ((n : ℝ) - k + 1) := by
  have hr : Aᵀ.rank = Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin] using paperlib_frame_rank A hA
  have h := PaperLib.ProbabilityTheory.integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_le
    hr (1 : Matrix (Fin n) (Fin n) ℝ)
  have hintegral := paperlib_volume_residual_expectation A hA
  simp only [Matrix.transpose_transpose, Fintype.card_fin,
    frame_projection_residual_sq A hA] at h
  dsimp only at hintegral
  rw [hintegral] at h
  linarith

open scoped Matrix.Norms.Frobenius in
theorem paperlib_volume_inv_trace_eq_of_full_support {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hfull : ∀ J : Finset (Fin n), J.card = k → (volumeWeight A J) ≠ 0) :
    ∑ J : Finset (Fin n), volumeWeight A J * volumeBasisInvTrace A J =
      (k : ℝ) * ((n : ℝ) - k + 1) := by
  have hr : Aᵀ.rank = Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin] using paperlib_frame_rank A hA
  have hgen (J : Finset (Fin n)) (hJ : J.card = Fintype.card (Fin k)) :
      ∃ e : Fin k ≃ J, IsUnit (Aᵀ.submatrix (Subtype.val ∘ e) id) := by
    have hc : J.card = k := by simpa only [Fintype.card_fin] using hJ
    let e : Fin k ≃ J := (J.orderIsoOfFin hc).toEquiv
    have hsub : Aᵀ.submatrix (Subtype.val ∘ e) id = (colsSubmatrix A J hc)ᵀ := by
      ext i j
      simp [e, colsSubmatrix, Matrix.submatrix_apply, ← coe_orderIsoOfFin_apply]
    refine ⟨e, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, hsub, Matrix.det_transpose]
    apply Ne.isUnit
    intro hd
    exact hfull J hc (by rw [volumeWeight_eq A hc, hd, zero_pow (by decide)])
  have h := PaperLib.ProbabilityTheory.integral_frobenius_norm_sq_mul_volSampleLSMatrix_sub_eq
    hr hgen (1 : Matrix (Fin n) (Fin n) ℝ)
  have hintegral := paperlib_volume_residual_expectation A hA
  simp only [Matrix.transpose_transpose, Fintype.card_fin,
    frame_projection_residual_sq A hA] at h
  dsimp only at hintegral
  rw [hintegral] at h
  linarith

theorem paperlib_volume_inv_trace_eq_local {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    ∑ J : Finset (Fin n), volumeWeight A J * volumeBasisInvTrace A J =
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeight A J * selectedInvTrace A J := by
  classical
  have hs : (∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeight A J * volumeBasisInvTrace A J) =
      ∑ J : Finset (Fin n), volumeWeight A J * volumeBasisInvTrace A J := by
    refine sum_subset (subset_univ _) fun J _ hJ => ?_
    have hc : J.card ≠ k := fun heq => hJ (mem_powersetCard.mpr ⟨subset_univ _, heq⟩)
    simp [volumeWeight, hc]
  rw [← hs]
  refine sum_congr rfl fun J hj => ?_
  have hJ := (mem_powersetCard.mp hj).2
  by_cases hw : volumeWeight A J = 0
  · simp [hw]
  have hG : (selectedColGram A J).det ≠ 0 := by
    rwa [← volumeWeight_eq_selectedColGram_det A hJ]
  have hcast : selectedColGramCast A J hJ = (colsSubmatrix A J hJ)ᵀ * colsSubmatrix A J hJ := by
    ext i j
    simp [selectedColGramCast_apply, colsSubmatrix, Matrix.mul_apply]
  rw [volumeBasisInvTrace, dite_eq_left hJ, Matrix.mul_inv_rev, Matrix.trace_mul_comm,
    ← Matrix.mul_inv_rev, ← hcast, selectedColGramCast_inv_trace A J hJ hG, selectedInvTrace]

/-- Markov bound on the actual inverse trace, derived from the PaperLib
least-squares residual inequality and the finite volume law. -/
theorem paperlib_volume_inv_trace_markov {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) {t : ℝ} (ht : 0 < t) :
    ∑ J ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun J => t < selectedInvTrace A J), volumeWeight A J ≤
        t⁻¹ * ((k : ℝ) * ((n : ℝ) - k + 1)) := by
  classical
  let s := (univ : Finset (Fin n)).powersetCard k
  have hv (J : Finset (Fin n)) : 0 ≤ volumeWeight A J := volumeWeight_nonneg A J
  have hx (J : Finset (Fin n)) : 0 ≤ volumeWeight A J * selectedInvTrace A J := by
    by_cases hd : (selectedColGram A J).det = 0
    · rw [selectedInvTrace, Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hd])]
      simp
    · have he := gram_inv_is_gram A J hd
      rw [selectedInvTrace, ← he, ← frobenius_sq_eq_trace]
      exact mul_nonneg (hv J) (sq_nonneg _)
  have h := weightedMarkov s (volumeWeight A) (fun J => volumeWeight A J * selectedInvTrace A J)
    (fun J _ => hv J) (fun J _ => hx J) ht
  have hevent : ∑ J ∈ s.filter (fun J => t < selectedInvTrace A J), volumeWeight A J =
      ∑ J ∈ s.filter (fun J => volumeWeight A J * t < volumeWeight A J * selectedInvTrace A J),
        volumeWeight A J := by
    simp only [Finset.sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases hz : volumeWeight A J = 0
    · simp [hz]
    · have hp := lt_of_le_of_ne (hv J) (Ne.symm hz)
      simp only [mul_lt_mul_iff_right₀ hp]
  rw [hevent]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le))
  rw [← paperlib_volume_inv_trace_eq_local A]
  exact paperlib_volume_inv_trace_le A hA

end StructuredColumnSelection
