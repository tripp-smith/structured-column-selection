import PaperLib.Analysis.Matrix.VolumeSampling
import PaperLib.Analysis.Matrix.CompactSVD
import StructuredColumnSelection.VolumeWeights

namespace StructuredColumnSelection

open Matrix MeasureTheory
open scoped Matrix

/-! Square volume sampling with a relative singular-value threshold. The best-of-m
law uses independent proposals and selects the largest smallest singular value. -/

theorem sigmaMin_volume_good_mass {k n : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : 0 < X.singularValue (k - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    let hdet := Matrix.det_transpose_mul_self_pos_of_singularValue_min_pos hk hX
    let t := X.singularValue (k - 1) * Real.sqrt (δ / ((k : ℝ) * ((n : ℝ) - k + 1)))
    1 - δ ≤ (X.volumeSamplingPMF hdet).toMeasure.real
      {S | t ≤ (X.rowSetSubmatrix S).singularValue (k - 1)} := by
  intro hdet t
  have h := Matrix.volumeSamplingPMF_measureReal_singularValue_ge_of_pos hk hX
    (c := δ⁻¹) (inv_pos.mpr hδ)
  dsimp only at h
  have hc : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn := Matrix.le_of_singularValue_min_pos hk hX
  have hd : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hinv : δ⁻¹ * (k : ℝ) * ((n : ℝ) - k + 1) =
      (δ / ((k : ℝ) * ((n : ℝ) - k + 1)))⁻¹ := by
    field_simp [hδ.ne', hc.ne', hd.ne']
  simpa only [t, hinv, Real.sqrt_inv, div_inv_eq_mul, one_div, inv_inv, one_mul] using h

theorem sigmaMin_volume_amplified_good_mass {k n m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : 0 < X.singularValue (k - 1)) :
    let hdet := Matrix.det_transpose_mul_self_pos_of_singularValue_min_pos hk hX
    let t := X.singularValue (k - 1) / Real.sqrt (2 * (k : ℝ) * ((n : ℝ) - k + 1))
    1 - (1 / 2 : ℝ) ^ m ≤ (Matrix.volumeSamplingAmplifiedPMF hm X hdet).toMeasure.real
      {S | t ≤ (X.rowSetSubmatrix S).singularValue (k - 1)} :=
  Matrix.volumeSamplingAmplifiedPMF_measureReal_singularValue_ge hk hm hX

theorem singularValue_of_orthogonalColumns {k n : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (hX : Xᵀ * X = 1) (hkn : k ≤ n)
    {i : ℕ} (hi : i < k) : X.singularValue i = 1 := by
  let D : Matrix.CompactSVD n k k := ⟨X, fun _ => 1, 1⟩
  have hD : D.IsCompactSVD X := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨hX, ?_, fun _ => zero_le_one, ?_⟩
    · simp [D]
    · simp [D, Matrix.CompactSVD.eval]
  have heq : k = min n k := (min_eq_right hkn).symm
  have hThin : (D.castRank heq).IsOrderedThinSVD X :=
    ⟨hD.castRank heq, fun _ _ _ => le_rfl⟩
  have h := hThin.singularValues_eq ⟨i, by rw [← heq]; exact hi⟩
  exact h.symm

theorem sigmaMin_parseval_good_mass {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {δ : ℝ} (hδ : 0 < δ) :
    let hdet : 0 < ((Aᵀ)ᵀ * Aᵀ).det := by
      rw [Matrix.transpose_transpose, show A * Aᵀ = 1 from hA, Matrix.det_one]
      exact zero_lt_one
    let t := Real.sqrt (δ / ((k : ℝ) * ((n : ℝ) - k + 1)))
    1 - δ ≤ (Aᵀ.volumeSamplingPMF hdet).toMeasure.real
      {S | t ≤ (Aᵀ.rowSetSubmatrix S).singularValue (k - 1)} := by
  intro hdet t
  have hX : (Aᵀ)ᵀ * Aᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using (show A * Aᵀ = 1 from hA)
  have hkn : k ≤ n := by
    have hr : A.rank = k := by
      rw [← Matrix.rank_self_mul_transpose A, show A * Aᵀ = 1 from hA,
        Matrix.rank_one, Fintype.card_fin]
    simpa only [hr, Fintype.card_fin] using A.rank_le_card_width
  have hs : Aᵀ.singularValue (k - 1) = 1 :=
    singularValue_of_orthogonalColumns _ hX hkn (by omega)
  have hp : 0 < Aᵀ.singularValue (k - 1) := by rw [hs]; exact zero_lt_one
  simpa only [hs, one_mul, t] using sigmaMin_volume_good_mass hk hp hδ

/-- A rational one-row Parseval frame with a selectable column tending to zero. -/
noncomputable def smallColumnFrame (u : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ j => if j = 0 then 2 * u / (1 + u ^ 2) else (u ^ 2 - 1) / (1 + u ^ 2)

theorem smallColumnFrame_orthogonal (u : ℝ) : OrthogonalRows (smallColumnFrame u) := by
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two, smallColumnFrame]
  field_simp
  ring

theorem smallColumnFrame_first_weight (u : ℝ) :
    volumeWeight (smallColumnFrame u) {0} = (2 * u / (1 + u ^ 2)) ^ 2 := by
  rw [volumeWeight_eq (smallColumnFrame u) (by simp)]
  simp [colsSubmatrix, smallColumnFrame, Matrix.det_unique]

end StructuredColumnSelection
