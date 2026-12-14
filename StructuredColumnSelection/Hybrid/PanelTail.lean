import StructuredColumnSelection.Hybrid.PanelExpectation
import StructuredColumnSelection.Hybrid.ProposalBudget
import StructuredColumnSelection.InvSpectralBound

namespace StructuredColumnSelection
open Finset Matrix Classical

variable {k m n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)

lemma selected_rowGram (H : Finset (Fin n)) :
    selectedCols A H * (selectedCols A H)ᵀ = retainedGram A H := by
  ext i j
  change (∑ t, A i (H.orderEmbOfFin rfl t) * A j (H.orderEmbOfFin rfl t)) = ∑ t ∈ H, A i t * A j t
  conv => rhs; rw [← image_orderEmbOfFin_univ H rfl, sum_image (H.orderEmbOfFin rfl).injective.injOn]

lemma panel_energy (H : Finset (Fin n)) (y : Fin k → ℝ) :
    vecEnergy ((selectedCols A H)ᵀ *ᵥ y) = retainedTransposeEnergy A H y := by
  unfold retainedTransposeEnergy vecEnergy
  conv => rhs; rw [← image_orderEmbOfFin_univ H rfl, sum_image (H.orderEmbOfFin rfl).injective.injOn]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm]
  rfl

/-- The inverse acts on row coordinates even when H is rectangular. -/
lemma panel_dual (H : Finset (Fin n)) (h : (retainedGram A H).det ≠ 0)
    (x : Fin k → ℝ) :
    let B := selectedCols A H
    let z := (retainedGram A H)⁻¹ *ᵥ x
    B *ᵥ (Bᵀ *ᵥ z) = x ∧ vecEnergy (Bᵀ *ᵥ z) = x ⬝ᵥ z := by
  intro B z
  have hi : B *ᵥ (Bᵀ *ᵥ z) = x := by
    unfold z B
    rw [Matrix.mulVec_mulVec, selected_rowGram, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h.isUnit, Matrix.one_mulVec]
  refine ⟨hi, ?_⟩
  rw [vecEnergy_eq_dot, transpose_mulVec_dot, hi, dotProduct_comm]

lemma panel_shift_psd (hA : OrthogonalRows A) (H : Finset (Fin n))
    (h : (retainedGram A H).det ≠ 0) : ((retainedGram A H)⁻¹ - 1).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · have hs : (retainedGram A H)ᵀ = retainedGram A H := by
      rw [← selected_rowGram, Matrix.transpose_mul, Matrix.transpose_transpose]
    change ((retainedGram A H)⁻¹ - 1)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show ((retainedGram A H)⁻¹)ᴴ = ((retainedGram A H)⁻¹)ᵀ by ext; simp,
      Matrix.transpose_nonsing_inv, hs]
  · intro x
    obtain ⟨hi, he⟩ := panel_dual A H h x
    have hl := selectedCols_mulVec_energy_le A hA H
      ((selectedCols A H)ᵀ *ᵥ ((retainedGram A H)⁻¹ *ᵥ x))
    rw [hi, he] at hl
    simpa only [star_trivial, sub_mulVec_eq, one_mulVec_eq, dotProduct_sub_eq,
      ← vecEnergy_eq_dot] using sub_nonneg.mpr hl

theorem panel_shift_energy (hA : OrthogonalRows A) (H : Finset (Fin n))
    (h : (retainedGram A H).det ≠ 0) (x : Fin k → ℝ) :
    vecEnergy x ≤ ((retainedGram A H)⁻¹.trace - k + 1) * retainedTransposeEnergy A H x := by
  let B := selectedCols A H
  let z := (retainedGram A H)⁻¹ *ᵥ x
  obtain ⟨hi, he⟩ := panel_dual A H h x
  have hd : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ z) = vecEnergy x := by
    rw [transpose_mulVec_dot, hi, vecEnergy_eq_dot]
  have hc := energy_cauchy (Bᵀ *ᵥ x) (Bᵀ *ᵥ z)
  rw [hd, he, pow_two] at hc
  have hp := panel_shift_psd A hA H h
  have hb := inv_quad_le_shifted_trace _ hp x
  rw [← panel_energy]
  by_cases hx : vecEnergy x = 0
  · have ht := hp.trace_nonneg
    rw [trace_sub, trace_one, Fintype.card_fin] at ht
    rw [hx]
    exact mul_nonneg (by linarith) (vecEnergy_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (vecEnergy_nonneg _) (Ne.symm hx))
  exact hc.trans ((mul_le_mul_of_nonneg_left hb (vecEnergy_nonneg _)).trans_eq
    (by unfold B; ring))

/-- Markov with an excess charged only at positive mass. The zero-mean
case is separate so the exact full-panel endpoint has threshold one. -/
private theorem excess_tail {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (good : ι → Prop) [DecidablePred good] {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 < δ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (htot : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, 0 < p i → 0 ≤ x i)
    (hg : ∀ i ∈ s, 0 < p i → x i ≤ t → good i)
    (hmean : ∑ i ∈ s, p i * x i ≤ δ * t) :
    1 - δ ≤ ∑ i ∈ s.filter good, p i := by
  have hn (i) (hi : i ∈ s) : 0 ≤ p i * x i := by
    rcases (hp i hi).eq_or_lt with h | h
    · rw [← h, zero_mul]
    exact mul_nonneg h.le (hx i hi h)
  rcases ht.eq_or_lt with h | h
  · subst t
    have he : ∑ i ∈ s.filter good, p i = ∑ i ∈ s, p i := by
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      rcases (hp i hi).eq_or_lt with hz | hz
      · simp [← hz]
      have hle := (single_le_sum hn hi).trans hmean
      rw [mul_zero] at hle
      exact ite_eq_left (hg i hi hz (nonpos_of_mul_nonpos_right hle hz))
    rw [he, htot]
    linarith
  have hb : (∑ i ∈ s.filter (fun i => ¬good i), p i) * t ≤ δ * t := by
    rw [sum_mul, sum_filter]
    refine le_trans (sum_le_sum fun i hi => ?_) hmean
    by_cases hb : good i
    · simpa [hb] using hn i hi
    rw [ite_eq_left hb]
    rcases (hp i hi).eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun he => hb (hg i hi hz he))) hz.le
  have hbad := le_of_mul_le_mul_right hb h
  have hpart := sum_filter_add_sum_filter_not s good p
  linarith

noncomputable def panelThreshold (k m n : ℕ) (δ : ℝ) : ℝ :=
  1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ)

theorem stopped_shifted_panel_good_mass (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤ panelThreshold k m n δ * retainedTransposeEnergy A H y),
      reverseEndpointMass A (n-m) univ H := by
  let p := reverseEndpointMass A (n-m) univ
  let t := (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ)
  have hp (H : Finset (Fin n)) (hH : H ∈ univ.powersetCard m) :
      p H = (panelCount k m n)⁻¹ * retainedVolume A H :=
    stopped_panel_mass A hA hkm hmn (mem_powersetCard.mp hH).2
  have hdet (H : Finset (Fin n)) (hH : H ∈ univ.powersetCard m) (hw : 0 < p H) :
      (retainedGram A H).det ≠ 0 := by
    intro hz
    rw [hp H hH, retainedVolume_eq_det_gram, hz, mul_zero] at hw
    exact lt_irrefl _ hw
  refine excess_tail _ p (fun H => (retainedGram A H)⁻¹.trace - k) _ (t := t)
    (by unfold t; positivity) hδ ?_ (stopped_panel_total A hA hkm hmn) ?_ ?_ ?_
  · intro H hH
    rw [hp H hH]
    exact mul_nonneg (inv_nonneg.mpr (panelCount_pos k hmn).le) (retainedVolume_nonneg A H)
  · intro H hH hw
    have ht := (panel_shift_psd A hA H (hdet H hH hw)).trace_nonneg
    rwa [trace_sub, trace_one, Fintype.card_fin] at ht
  · intro H hH hw ht y
    refine (panel_shift_energy A hA H (hdet H hH hw) y).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    change _ ≤ 1 + t
    linarith
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, p, stopped_panel_total A hA hkm hmn, one_mul]
    refine (sub_le_sub_right (stopped_expected_inv_trace_le A hA hkm hmn) _).trans_eq ?_
    have hp' : 0 < ((m+1-k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m+1-k)
    have hs : ((n+1-k : ℕ) : ℝ) = ((m+1-k : ℕ) : ℝ) + (n-m : ℕ) := by
      exact_mod_cast (by omega : n+1-k = m+1-k + (n-m))
    unfold t
    rw [hs]
    field_simp
    ring

open Classical in
theorem shifted_refinement_good_mass {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := panelThreshold k m n δ
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H := by
  exact certified_refinement_of_panel_mass A select hcert
    (t := panelThreshold k m n δ) (by unfold panelThreshold; positivity)
    (stopped_shifted_panel_good_mass A hA hkm hmn hδ)

open Classical in
theorem budgeted_shifted_refinement_good_mass {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := panelThreshold k m n δ
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) -
        2 * ((n-m : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), budgetedReverseEndpointMass A m B (n-m) univ H := by
  exact (sub_le_sub_right (shifted_refinement_good_mass A hA hkm hmn select hcert hδ) _).trans
    (budgeted_stopped_event_mass_ge A hA hkm hmn B _)

/-- Put u=m-k, d=n-k, a=k f² and b=k/δ. The combined conditioning
threshold lies above the chord between its endpoints. Choosing an
intermediate width for a better worst-case bound alone cannot help. -/
theorem panel_tradeoff_chord (u d a b : ℝ) (hu : 0 ≤ u) (hud : u ≤ d)
    (ha : 1 ≤ a) (hb : 0 ≤ b) :
    1 + b * (d-u) + a*u ≤ (1 + a*u) * (1 + b * (d-u) / (1+u)) := by
  have hp : 0 < 1 + u := by positivity
  have he : (1 + a*u) * (1 + b * (d-u) / (1+u)) =
      1 + b * (d-u) + a*u + b * (a-1) * u * (d-u) / (1+u) := by
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ha)) hu) (sub_nonneg.mpr hud)) hp.le)

end StructuredColumnSelection
