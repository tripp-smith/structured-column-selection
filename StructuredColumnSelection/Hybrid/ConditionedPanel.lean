import StructuredColumnSelection.Hybrid.PanelTail
import StructuredColumnSelection.PaperLibBridge.SpectralSelection

namespace StructuredColumnSelection
open Finset Matrix Classical

variable {k m n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)

lemma retainedVolume_mul_left (W : Matrix (Fin k) (Fin k) ℝ) (H : Finset (Fin n)) :
    retainedVolume (W * A) H = W.det ^ 2 * retainedVolume A H := by
  unfold retainedVolume
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have h := (mem_powersetCard.mp hJ).2
  have he : colsSubmatrix (W * A) J h = W * colsSubmatrix A J h := by
    ext i j
    simp [colsSubmatrix, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [volumeWeight_eq _ h, volumeWeight_eq _ h, he, Matrix.det_mul, mul_pow]

/-- Explicit normalized law with the raw frame determinant in the denominator. -/
theorem fullRank_stopped_mass (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n)
    (H : Finset (Fin n)) (hc : H.card = m) :
    reverseEndpointMass A (n - m) univ H =
      retainedVolume A H / (panelCount k m n * (A * Aᵀ).det) := by
  have he := panel_weighted_mass A hkm hmn hc
  rw [div_mul_eq_div_div, eq_div_iff hr, mul_comm, he, div_eq_inv_mul]

/-- A change of row coordinates preserves every endpoint mass. -/
theorem stopped_mass_mul_left (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n)
    (W : Matrix (Fin k) (Fin k) ℝ) (hw : W.det ≠ 0) (H : Finset (Fin n)) :
    reverseEndpointMass (W * A) (n-m) univ H = reverseEndpointMass A (n-m) univ H := by
  have hv : retainedVolume A univ ≠ 0 := by
    change (∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeight A J) ≠ 0
    rwa [volumeWeights_sum_eq_det_mul_transpose]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hw) hv)
  conv => lhs; rw [← retainedVolume_mul_left, reverse_endpoint_stopped_weighted
    (W * A) hkm (n-m) univ H (by simp; omega), retainedVolume_mul_left]
  rw [mul_assoc (W.det ^ 2) (retainedVolume A univ),
    reverse_endpoint_stopped_weighted A hkm (n-m) univ H (by simp; omega)]
  split_ifs <;> ring

lemma retained_energy_mul_left (W : Matrix (Fin k) (Fin k) ℝ) (H : Finset (Fin n))
    (z : Fin k → ℝ) :
    retainedTransposeEnergy (W * A) H z = retainedTransposeEnergy A H (Wᵀ *ᵥ z) := by
  unfold retainedTransposeEnergy
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_mulVec_dot]
  rfl

/-- Supply any positive lower bound on squared frame energy. The bound
transfers to the original columns without any pivot-order hypothesis. -/
theorem conditioned_panel_good_mass (hr : (A * Aᵀ).det ≠ 0)
    (hkm : k ≤ m) (hmn : m ≤ n) {a δ : ℝ} (ha : 0 < a)
    (hlower : ∀ x, a * vecEnergy x ≤ vecEnergy (Aᵀ *ᵥ x)) (hd : 0 < δ) :
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ x : Fin k → ℝ,
        vecEnergy x ≤ panelThreshold k m n δ / a * retainedTransposeEnergy A H x),
      reverseEndpointMass A (n-m) univ H := by
  obtain ⟨W, hw, hB⟩ := exists_rowWhitening A hr
  have ht : IsUnit (Wᵀ).det := by rw [det_transpose]; exact hw.isUnit
  have hs := stopped_shifted_panel_good_mass (W * A) hB hkm hmn hd
  simp_rw [stopped_mass_mul_left A hr hkm hmn W hw] at hs
  refine hs.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro H hH
    obtain ⟨hc, hg⟩ := mem_filter.mp hH
    refine mem_filter.mpr ⟨hc, fun x => ?_⟩
    let z := (Wᵀ)⁻¹ *ᵥ x
    have hz : Wᵀ *ᵥ z = x := by
      unfold z
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]
    have he : vecEnergy (Aᵀ *ᵥ x) = vecEnergy z := by
      have heq : (W * A)ᵀ *ᵥ z = Aᵀ *ᵥ x := by
        rw [transpose_mul, ← Matrix.mulVec_mulVec, hz]
      rw [← heq, vecEnergy_eq_dot, transpose_mulVec_dot, Matrix.mulVec_mulVec,
        show (W * A) * (W * A)ᵀ = 1 from hB, Matrix.one_mulVec, vecEnergy_eq_dot]
    have hb := hg z
    rw [retained_energy_mul_left, hz, ← he] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact (hlower x).trans hb
  · intro H hH _
    rw [← stopped_mass_mul_left A hr hkm hmn W hw,
      stopped_panel_mass _ hB hkm hmn (mem_powersetCard.mp (mem_filter.mp hH).1).2]
    exact mul_nonneg (inv_nonneg.mpr (panelCount_pos k hmn).le) (retainedVolume_nonneg _ _)

theorem conditioned_refinement_good_mass {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0)
    {a : ℝ} (ha : 0 < a) (hlower : ∀ x, a * vecEnergy x ≤ vecEnergy (Aᵀ *ᵥ x))
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := panelThreshold k m n δ / a
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H := by
  exact certified_refinement_of_panel_mass A select hcert
    (t := panelThreshold k m n δ / a) (by unfold panelThreshold; positivity)
    (conditioned_panel_good_mass A hr hkm hmn ha hlower hδ)

end StructuredColumnSelection
