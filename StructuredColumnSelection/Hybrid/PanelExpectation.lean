import StructuredColumnSelection.Hybrid.VolumeQRCP
import Mathlib.Analysis.Matrix.Order

/-! Rectangular volume sampling. The inverse expectation of Dereziński and
Warmuth (2018), Theorem 6, with the missing singular terms made explicit. -/
namespace StructuredColumnSelection
open Finset Matrix
open scoped MatrixOrder

variable {k m n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)

/-- Restrict the square-minor identity to the columns of H. -/
theorem panel_adjugate_sum (H : Finset (Fin n)) :
    ∑ J ∈ H.powersetCard k, volumeWeightedInvGram A J =
      ((H.card + 1 - k : ℕ) : ℝ) • (retainedGram A H).adjugate := by
  let e := H.orderEmbOfFin rfl
  let X := A.submatrix id e
  have him : (univ : Finset (Fin H.card)).map e.toEmbedding = H := by
    rw [Finset.map_eq_image]
    exact image_orderEmbOfFin_univ H rfl
  have hgram : X * Xᵀ = retainedGram A H := by
    ext i j
    change (∑ t, A i (e t) * A j (e t)) = ∑ t ∈ H, A i t * A j t
    exact (Finset.sum_map _ e.toEmbedding (fun t => A i t * A j t)).symm.trans
      (congrArg (fun U => ∑ t ∈ U, A i t * A j t) him)
  rw [← hgram, ← volumeWeightedInvGrams_sum]
  have he : H.powersetCard k =
      (univ.powersetCard k).map (mapEmbedding e.toEmbedding).toEmbedding := by
    rw [← powersetCard_map, him]
  rw [he, sum_map]
  refine sum_congr rfl fun S hS => ?_
  have hs := (mem_powersetCard.mp hS).2
  have ht : (S.map e.toEmbedding).card = k := by rw [card_map, hs]
  have hord : (fun i => e (S.orderEmbOfFin hs i)) =
      (S.map e.toEmbedding).orderEmbOfFin ht := by
    refine orderEmbOfFin_unique ht ?_ (e.strictMono.comp (S.orderEmbOfFin hs).strictMono)
    intro i
    exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hs i, rfl⟩
  have hcols : colsSubmatrix A (S.map e.toEmbedding) ht = colsSubmatrix X S hs := by
    ext i j
    exact congrArg (A i) (congrFun hord j).symm
  change volumeWeightedInvGram A (S.map e.toEmbedding) = _
  rw [volumeWeightedInvGram_eq A ht, volumeWeightedInvGram_eq X hs, hcols]

/-- Each basis has the same number of size-m extensions, including zero minors. -/
theorem sum_panel_subsets {V : Type*} [AddCommMonoid V] (hkm : k ≤ m)
    (v : Finset (Fin n) → V) :
    ∑ H ∈ (univ : Finset (Fin n)).powersetCard m, ∑ J ∈ H.powersetCard k, v J =
      (n-k).choose (m-k) • ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, v J := by
  have hf (H : Finset (Fin n)) :
      ∑ J ∈ H.powersetCard k, v J =
        ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, if J ⊆ H then v J else 0 := by
    rw [← sum_filter]
    congr 1
    ext J
    simp [mem_powersetCard, and_comm]
  simp_rw [hf]
  rw [sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hc := (mem_powersetCard.mp hJ).2
  rw [← sum_filter, sum_const, card_filter_powersetCard_subset J univ m
    (subset_univ _) (hc.symm ▸ hkm), card_univ, Fintype.card_fin, hc]
  simp

theorem panel_adjugate_nonneg (H : Finset (Fin n)) (hk : k ≤ H.card) :
    0 ≤ (retainedGram A H).adjugate := by
  have hp : 0 < ((H.card + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H.card + 1 - k)
  have hs : 0 ≤ ∑ J ∈ H.powersetCard k, volumeWeightedInvGram A J := by
    refine sum_nonneg fun J hJ => ?_
    have hc := (mem_powersetCard.mp hJ).2
    rw [Matrix.nonneg_iff_posSemidef, volumeWeightedInvGram_eq A hc,
      Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose]
    simpa using Matrix.posSemidef_conjTranspose_mul_self (colsSubmatrix A J hc).adjugate
  rw [panel_adjugate_sum] at hs
  simpa [inv_smul_smul₀ hp.ne'] using smul_nonneg (inv_nonneg.mpr hp.le) hs

/-- The normalizer counts all completions of a sampled basis. -/
def panelCount (k m n : ℕ) : ℝ := ((n-k).choose (m-k) : ℕ)

lemma panelCount_pos (k : ℕ) (hmn : m ≤ n) : 0 < panelCount k m n := by
  unfold panelCount
  exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hmn k)

theorem panel_adjugate_mean (hkm : k ≤ m) (hmn : m ≤ n) :
    (panelCount k m n)⁻¹ • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      (retainedGram A H).adjugate =
      (((n + 1 - k : ℕ) : ℝ) / ((m + 1 - k : ℕ) : ℝ)) • (A * Aᵀ).adjugate := by
  have hs := sum_panel_subsets hkm (volumeWeightedInvGram A)
  rw [volumeWeightedInvGrams_sum, ← Nat.cast_smul_eq_nsmul ℝ] at hs
  have h : ((m + 1 - k : ℕ) : ℝ) • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      (retainedGram A H).adjugate =
      panelCount k m n • (((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ).adjugate) := by
    rw [Finset.smul_sum]
    refine Eq.trans ?_ hs
    refine sum_congr rfl fun H hH => ?_
    rw [panel_adjugate_sum, (mem_powersetCard.mp hH).2]
  have hp : 0 < ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - k)
  rw [← inv_smul_smul₀ hp.ne' (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
    (retainedGram A H).adjugate), h, smul_comm (panelCount k m n)⁻¹,
    inv_smul_smul₀ (panelCount_pos k hmn).ne', smul_smul, div_eq_inv_mul]

lemma stopped_panel_mass (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n)
    {H : Finset (Fin n)} (hH : H.card = m) :
    reverseEndpointMass A (n-m) univ H = (panelCount k m n)⁻¹ * retainedVolume A H := by
  rw [reverse_stopped_volume_law A hA hkm hmn, ite_eq_left hH,
    stoppedVolumeFactor_eq_inv_choose hkm, Nat.add_sub_of_le hmn]
  rfl

theorem stopped_panel_total (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) :
    ∑ H ∈ (univ : Finset (Fin n)).powersetCard m, reverseEndpointMass A (n-m) univ H = 1 := by
  calc
    _ = (panelCount k m n)⁻¹ * ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
        retainedVolume A H := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun H hH => stopped_panel_mass A hA hkm hmn (mem_powersetCard.mp hH).2
    _ = 1 := by
      unfold retainedVolume
      rw [sum_panel_subsets hkm, volumeWeights_sum_eq_one A hA, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (panelCount_pos k hmn).ne'

/-- Zero-mass singular panels may contribute nonzero adjugates. -/
noncomputable def panelDefect (m : ℕ) :=
  (panelCount k m n)⁻¹ • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
    if retainedVolume A H = 0 then (retainedGram A H).adjugate else 0

theorem panelDefect_nonneg (hkm : k ≤ m) : 0 ≤ panelDefect A m := by
  unfold panelDefect panelCount
  refine smul_nonneg (by positivity) (sum_nonneg fun H hH => ?_)
  split_ifs
  · exact panel_adjugate_nonneg A H (by rw [(mem_powersetCard.mp hH).2]; exact hkm)
  · exact le_rfl

lemma panel_weighted_mass (hkm : k ≤ m) (hmn : m ≤ n) {H : Finset (Fin n)}
    (hH : H.card = m) :
    (A * Aᵀ).det * reverseEndpointMass A (n-m) univ H =
      (panelCount k m n)⁻¹ * retainedVolume A H := by
  have h := reverse_endpoint_stopped_weighted A hkm (n-m) univ H (by simp; omega)
  rw [ite_eq_left ⟨subset_univ _, hH⟩, stoppedVolumeFactor_eq_inv_choose hkm,
    Nat.add_sub_of_le hmn, show retainedVolume A univ = (A * Aᵀ).det from
      volumeWeights_sum_eq_det_mul_transpose A] at h
  exact h

theorem panel_weighted_invGram (hkm : k ≤ m) (hmn : m ≤ n) :
    (A * Aᵀ).det • (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H • (retainedGram A H)⁻¹) + panelDefect A m =
      (((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ)) • (A * Aᵀ).adjugate := by
  rw [← panel_adjugate_mean A hkm hmn, panelDefect, smul_sum, smul_sum, smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun H hH => ?_
  rw [smul_smul, panel_weighted_mass A hkm hmn (mem_powersetCard.mp hH).2, ← smul_smul]
  by_cases hz : retainedVolume A H = 0
  · simp [hz]
  have hdet : (retainedGram A H).det ≠ 0 := by rwa [← retainedVolume_eq_det_gram]
  have he : retainedVolume A H • (retainedGram A H)⁻¹ = (retainedGram A H).adjugate := by
    rw [retainedVolume_eq_det_gram, Matrix.inv_def, Ring.inverse_eq_inv,
      smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [ite_eq_right hz, smul_zero, add_zero, he]

theorem fullRank_panel_invGram (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n) :
    (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H • (retainedGram A H)⁻¹) +
      (A * Aᵀ).det⁻¹ • panelDefect A m =
      (((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ)) • (A * Aᵀ)⁻¹ := by
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => (A * Aᵀ).det⁻¹ • M)
    (panel_weighted_invGram A hkm hmn)
  rw [smul_add, inv_smul_smul₀ hr, smul_comm (A * Aᵀ).det⁻¹] at h
  rw [Matrix.inv_def (A * Aᵀ), Ring.inverse_eq_inv]
  exact h

theorem stopped_invGram_add_singular_eq (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) :
    (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H • (retainedGram A H)⁻¹) + panelDefect A m =
      (((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have h := panel_weighted_invGram A hkm hmn
  rwa [show A * Aᵀ = 1 from hA, Matrix.adjugate_one, det_one, one_smul] at h

theorem stopped_expected_inv_trace_le (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) :
    ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H * (retainedGram A H)⁻¹.trace ≤
      (k : ℝ) * ((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ) := by
  have ht := congrArg Matrix.trace (stopped_invGram_add_singular_eq A hA hkm hmn)
  rw [trace_add, trace_sum, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
  simp only [trace_smul, smul_eq_mul] at ht
  rw [mul_div_assoc, mul_comm]
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (Matrix.nonneg_iff_posSemidef.mp (panelDefect_nonneg A hkm)).trace_nonneg) ht

end StructuredColumnSelection
