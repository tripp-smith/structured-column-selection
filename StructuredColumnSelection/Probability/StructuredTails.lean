import StructuredColumnSelection.PaperLibBridge.SpectralSelection
import StructuredColumnSelection.PaperLibBridge.VolumeExpectation

namespace StructuredColumnSelection

open Matrix MeasureTheory
open scoped Matrix

private theorem singularValue_min_ge_of_inverse_energy {k : ℕ} (hk : 1 ≤ k)
    (B : Matrix (Fin k) (Fin k) ℝ) {t : ℝ} (ht : 0 < t)
    (henergy : ∀ x : Fin k → ℝ, vecEnergy x ≤ t * vecEnergy (B *ᵥ x)) :
    (Real.sqrt t)⁻¹ ≤ B.singularValue (k - 1) := by
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨k - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  let v := B.toEuclideanLin.rightSingularBasis i
  have hn : ‖v‖ = 1 := B.toEuclideanLin.rightSingularBasis.norm_eq_one i
  have hBn : ‖B.toEuclideanLin v‖ = B.singularValue (k - 1) :=
    B.toEuclideanLin.norm_apply_rightSingularBasis i
  have hnorm (w : EuclideanSpace ℝ (Fin k)) : vecEnergy (WithLp.ofLp w) = ‖w‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq w).symm
  have hBv : B *ᵥ WithLp.ofLp v = WithLp.ofLp (B.toEuclideanLin v) := rfl
  have h := henergy (WithLp.ofLp v)
  rw [hBv, hnorm, hnorm, hn, hBn, one_pow] at h
  have hs : 0 ≤ B.singularValue (k - 1) := B.singularValue_nonneg _
  have hsq : (1 : ℝ) ^ 2 ≤ (B.singularValue (k - 1) * Real.sqrt t) ^ 2 := by
    rw [one_pow, mul_pow, Real.sq_sqrt ht.le, mul_comm]
    exact h
  rw [← one_div]
  exact (div_le_iff₀ (Real.sqrt_pos.2 ht)).mpr
    ((sq_le_sq₀ zero_le_one (mul_nonneg hs (Real.sqrt_nonneg _))).mp hsq)

/-- Every nonsingular basis in a Parseval equal-volume frame has the
minimum singular value bound obtained from the one-column exchange inequality. -/
theorem sigmaMin_basis_ge_of_equalVolumeBases {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (heq : EqualVolumeBases A)
    (J : Finset (Fin n)) (hJ : J.card = k) (hdet : (colsSubmatrix A J hJ).det ≠ 0) :
    (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹ ≤
      (colsSubmatrix A J hJ).singularValue (k - 1) := by
  have hG : (selectedColGram A J).det ≠ 0 := by
    rw [← volumeWeight_eq_selectedColGram_det A hJ, volumeWeight_eq A hJ]
    exact pow_ne_zero _ hdet
  have hmax (L : Fin k → Fin n) : |(A.submatrix id L).det| ≤ |(colsSubmatrix A J hJ).det| := by
    by_cases hL : (A.submatrix id L).det = 0
    · simp [hL]
    · exact (heq L (J.orderEmbOfFin hJ) hL hdet).le
  apply singularValue_min_ge_of_inverse_energy hk _ (by positivity)
  intro x
  let x' : Fin J.card → ℝ := x ∘ finCongr hJ
  have hx : vecEnergy x' = vecEnergy x :=
    (finCongr hJ).sum_comp (fun j => x j ^ 2)
  have hmul : colsSubmatrix A J hJ *ᵥ x = selectedCols A J *ᵥ x' := by
    rw [colsSubmatrix_eq_selectedCols A hJ, Matrix.submatrix_mulVec_equiv]
    rfl
  simpa only [hx, ← hmul] using maxMinor_inverse_energy_le A hA J hJ hG hmax x'

/-- A single square volume draw from a Parseval equal-volume frame has zero
probability of falling below the stated positive singular value threshold. -/
theorem sigmaMin_volume_bad_mass_eq_zero_of_equalVolumeBases {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (heq : EqualVolumeBases A) :
    let hdet : 0 < (Aᵀᵀ * Aᵀ).det := by
      rw [Matrix.transpose_transpose, show A * Aᵀ = 1 from hA, Matrix.det_one]
      exact zero_lt_one
    (Aᵀ.volumeSamplingPMF hdet).toMeasure.real
      {S | (Aᵀ.rowSetSubmatrix S).singularValue (k - 1) <
        (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹} = 0 := by
  intro hdet
  let bad := {S | (Aᵀ.rowSetSubmatrix S).singularValue (k - 1) <
    (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹}
  suffices h : (Aᵀ.volumeSamplingPMF hdet).toMeasure bad = 0 by
    change ((Aᵀ.volumeSamplingPMF hdet).toMeasure bad).toReal = 0
    rw [h, ENNReal.toReal_zero]
  apply ((Aᵀ.volumeSamplingPMF hdet).toMeasure_apply_eq_zero_iff
    (Set.Finite.measurableSet (Set.toFinite bad))).mpr
  refine Set.disjoint_left.mpr fun S hS hbad => ?_
  have hB := Matrix.rowSetSubmatrix_det_ne_zero_of_mem_support hS
  rw [paperlib_rowSetSubmatrix_transpose, Matrix.det_transpose] at hB
  change (Aᵀ.rowSetSubmatrix S).singularValue (k - 1) <
    (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹ at hbad
  rw [paperlib_rowSetSubmatrix_transpose, Matrix.singularValue_transpose] at hbad
  exact (not_lt_of_ge (sigmaMin_basis_ge_of_equalVolumeBases hk A hA heq S.1 S.2 hB)) hbad

/-- In a discrete finite ensemble of Parseval frames, CPQR failure below the
equal-volume threshold is bounded by the mass of frames outside that class. -/
theorem sigmaMin_cpqr_bad_mass_le_non_equalVolumeBases {k n : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω)
    (A : Ω → Matrix (Fin k) (Fin n) ℝ) (hA : ∀ ω, OrthogonalRows (A ω)) :
    let score (ω : Ω) :=
      (colsSubmatrix (A ω) (cpqrSet (A ω)) (cpqrSet_card_eq _ (hA ω))).singularValue (k - 1)
    (p.map score).toMeasure.real (Set.Iio (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹) ≤
      p.toMeasure.real {ω | ¬ EqualVolumeBases (A ω)} := by
  intro score
  rw [← PMF.toMeasure_map score p (measurable_of_countable score),
    map_measureReal_apply (measurable_of_countable score) measurableSet_Iio]
  refine measureReal_mono ?_ (measure_ne_top p.toMeasure _)
  intro ω hbad heq
  have hJ := cpqrSet_card_eq (A ω) (hA ω)
  have hG := cpqrSet_gram_det_ne_zero (A ω) (hA ω)
  have hdet : (colsSubmatrix (A ω) (cpqrSet (A ω)) hJ).det ≠ 0 := by
    intro h
    apply hG
    rw [← volumeWeight_eq_selectedColGram_det (A ω) hJ, volumeWeight_eq (A ω) hJ, h]
    simp
  exact (not_lt_of_ge
    (sigmaMin_basis_ge_of_equalVolumeBases hk (A ω) (hA ω) heq _ hJ hdet)) hbad

end StructuredColumnSelection
