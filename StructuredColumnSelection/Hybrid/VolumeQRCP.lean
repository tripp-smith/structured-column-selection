import StructuredColumnSelection.VolumeSampling
import StructuredColumnSelection.ActualInverseExpectation
import PaperLib.LinearAlgebra.Matrix.MaxVolumeSubmatrix
import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR

namespace StructuredColumnSelection

open Matrix Finset
open scoped Matrix

/-- Normalizing factor from the successive weighted deletions when the
process stops at size `m` with underlying frame rank `k`. -/
noncomputable def stoppedVolumeFactor (k m : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (stoppedVolumeFactor k m r * (r + 1 : ℕ)) / ((m + (r + 1) - k : ℕ) : ℝ)

theorem stoppedVolumeFactor_eq_inv_choose {k m : ℕ} (hkm : k ≤ m) (r : ℕ) :
    stoppedVolumeFactor k m r = (((m + r - k).choose (m - k) : ℕ) : ℝ)⁻¹ := by
  induction r with
  | zero => simp [stoppedVolumeFactor]
  | succ r ih =>
    have hN : m + (r + 1) - k = (m + r - k) + 1 := by omega
    have hdiff : (m + r - k) + 1 - (m - k) = r + 1 := by omega
    have hc := Nat.choose_mul_succ_eq (m + r - k) (m - k)
    rw [hdiff] at hc
    have hcR : (((m + r - k).choose (m - k) : ℕ) : ℝ) * (((m + r - k) + 1 : ℕ) : ℝ) =
      ((((m + r - k) + 1).choose (m - k) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast hc
    have h₁ : ((m + r - k).choose (m - k) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m - k ≤ m + r - k by omega)).ne'
    have h₂ : (((m + r - k) + 1).choose (m - k) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m - k ≤ (m + r - k) + 1 by omega)).ne'
    have h₃ : (((m + r - k) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [stoppedVolumeFactor, ih, hN]
    field_simp [h₁, h₂, h₃]
    nlinarith only [hcR]

private lemma retainedVolume_mono {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {J S : Finset (Fin n)} (hJS : J ⊆ S) : retainedVolume A J ≤ retainedVolume A S := by
  unfold retainedVolume
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => volumeWeight_nonneg A T)
  intro T hT
  obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
  exact mem_powersetCard.mpr ⟨ht.trans hJS, hc⟩

private theorem stopped_endpoint_children_sum {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (S J : Finset (Fin n)) :
    ∑ i ∈ S, (if J ⊆ S.erase i ∧ J.card = m then retainedVolume A J else 0) =
      if J ⊆ S ∧ J.card = m then
        ((S.card - m : ℕ) : ℝ) * retainedVolume A J else 0 := by
  by_cases hJ : J ⊆ S ∧ J.card = m
  · simp only [subset_erase, hJ.1, hJ.2, true_and, and_true, ite_true]
    simpa only [hJ.2] using sum_avoiding_subset S J hJ.1 (retainedVolume A J)
  · have hz : ∀ i, ¬ (J ⊆ S.erase i ∧ J.card = m) := by
      intro i hi
      exact hJ ⟨hi.1.trans (erase_subset _ _), hi.2⟩
    simp [hJ, hz]

theorem reverse_endpoint_stopped_weighted {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hkm : k ≤ m) (r : ℕ) (S J : Finset (Fin n)) (hs : S.card = m + r) :
    retainedVolume A S * reverseEndpointMass A r S J =
      if J ⊆ S ∧ J.card = m then stoppedVolumeFactor k m r * retainedVolume A J else 0 := by
  induction r generalizing S with
  | zero =>
    by_cases heq : S = J
    · subst J
      simp [reverseEndpointMass, stoppedVolumeFactor, hs]
    · have hj : ¬ (J ⊆ S ∧ J.card = m) := by
        intro hc
        exact heq (eq_of_subset_of_card_le hc.1 (by omega)).symm
      simp [reverseEndpointMass, heq, hj]
  | succ r ih =>
    by_cases hV : retainedVolume A S = 0
    · rw [hV, zero_mul]
      split_ifs with hJ <;> try rfl
      have hz : retainedVolume A J = 0 :=
        le_antisymm (hV ▸ retainedVolume_mono A hJ.1) (retainedVolume_nonneg A _)
      simp [hz]
    · have hdne : ((S.card - k : ℕ) : ℝ) ≠ 0 := by
        have : 0 < S.card - k := by omega
        exact_mod_cast this.ne'
      rw [reverseEndpointMass, mul_sum]
      have hterm : ∀ i ∈ S,
          retainedVolume A S *
            (reverseDeleteProb A S i * reverseEndpointMass A r (S.erase i) J) =
          ((S.card - k : ℕ) : ℝ)⁻¹ * stoppedVolumeFactor k m r *
            (if J ⊆ S.erase i ∧ J.card = m then retainedVolume A J else 0) := by
        intro i hi
        have hc : (S.erase i).card = m + r := by rw [card_erase_of_mem hi]; omega
        calc
          _ = ((S.card - k : ℕ) : ℝ)⁻¹ *
              (retainedVolume A (S.erase i) * reverseEndpointMass A r (S.erase i) J) := by
            unfold reverseDeleteProb
            field_simp [hV, hdne]
          _ = _ := by rw [ih _ hc]; split_ifs <;> ring
      rw [sum_congr rfl hterm, ← mul_sum, stopped_endpoint_children_sum]
      split_ifs
      · have hr : S.card - m = r + 1 := by omega
        rw [stoppedVolumeFactor, hr, hs, div_eq_mul_inv]
        ring
      · simp

theorem reverse_stopped_volume_law {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) (J : Finset (Fin n)) :
    reverseEndpointMass A (n - m) univ J =
      if J.card = m then stoppedVolumeFactor k m (n - m) * retainedVolume A J else 0 := by
  have h := reverse_endpoint_stopped_weighted A hkm (n - m) univ J (by simp; omega)
  simpa only [retainedVolume_univ A hA, one_mul, subset_univ, true_and] using h

/-- Completing a volume-sampled basis to a larger panel cannot reduce the
probability of an event that is preserved by adding columns. -/
theorem reverse_stopped_volume_good_mass_mono {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (good : Finset (Fin n) → Prop) [DecidablePred good]
    (hmono : ∀ ⦃J H⦄, J ⊆ H → good J → good H) :
    ∑ J ∈ ((univ : Finset (Fin n)).powersetCard k).filter good, volumeWeight A J ≤
      ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter good,
        reverseEndpointMass A (n - m) univ H := by
  classical
  let bases := (univ : Finset (Fin n)).powersetCard k
  let panels := (univ : Finset (Fin n)).powersetCard m
  let q : ℝ := ((n - k).choose (m - k) : ℕ)
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast Nat.choose_pos (show m - k ≤ n - k by omega)
  have hfactor : stoppedVolumeFactor k m (n - m) = q⁻¹ := by
    rw [stoppedVolumeFactor_eq_inv_choose hkm, Nat.add_sub_of_le hmn]
  have hendpoint (H : Finset (Fin n)) (hH : H ∈ panels.filter good) :
      reverseEndpointMass A (n - m) univ H = q⁻¹ * retainedVolume A H := by
    have hc := (mem_powersetCard.mp (mem_filter.mp hH).1).2
    simp only [reverse_stopped_volume_law A hA hkm hmn, hfactor, hc, ite_true]
  have hbasisSum (H : Finset (Fin n)) :
      ∑ J ∈ bases, (if J ⊆ H then volumeWeight A J else 0) = retainedVolume A H := by
    rw [← Finset.sum_filter]
    congr 1
    ext J
    simp only [bases, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_comm
  have hupper (H : Finset (Fin n)) :
      ∑ J ∈ bases, (if J ⊆ H ∧ good J then volumeWeight A J else 0) ≤
        if good H then retainedVolume A H else 0 := by
    by_cases hG : good H
    · rw [ite_eq_left hG, ← hbasisSum]
      refine sum_le_sum fun J _ => ?_
      by_cases hSub : J ⊆ H
      · by_cases hGood : good J
        · simp [hSub, hGood]
        · simpa [hSub, hGood] using volumeWeight_nonneg A J
      · simp [hSub]
    · have hbad (J : Finset (Fin n)) : ¬ (J ⊆ H ∧ good J) := fun h => hG (hmono h.1 h.2)
      simp [hbad, hG]
  have hcount (J : Finset (Fin n)) (hJ : J ∈ bases) :
      ∑ H ∈ panels, (if J ⊆ H ∧ good J then volumeWeight A J else 0) =
        if good J then q * volumeWeight A J else 0 := by
    by_cases hG : good J
    · simp only [hG, and_true, ite_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := (mem_powersetCard.mp hJ).2
      rw [show (panels.filter (J ⊆ ·)).card = (n - k).choose (m - k) by
        simp only [panels, card_filter_powersetCard_subset J univ m (subset_univ _) (hc.symm ▸ hkm),
          card_univ, Fintype.card_fin, hc]]
    · simp [hG]
  calc
    ∑ J ∈ bases.filter good, volumeWeight A J =
        q⁻¹ * (q * ∑ J ∈ bases.filter good, volumeWeight A J) := by
      rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    _ = q⁻¹ * ∑ H ∈ panels, ∑ J ∈ bases,
          (if J ⊆ H ∧ good J then volumeWeight A J else 0) := by
      rw [Finset.sum_comm, sum_congr rfl hcount, Finset.mul_sum, Finset.sum_filter]
    _ ≤ q⁻¹ * ∑ H ∈ panels.filter good, retainedVolume A H := by
      rw [Finset.sum_filter]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun H _ => hupper H) (inv_nonneg.mpr hq.le)
    _ = _ := by rw [Finset.mul_sum]; exact sum_congr rfl fun H hH => (hendpoint H hH).symm

/-- The reduced panel also admits the column-pivoted QR factorization
used to compare with deterministic refinement. -/
theorem hybrid_panel_exists_pivotedQR {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (H : Finset (Fin n)) :
    ∃ (π : Equiv.Perm (Fin H.card)) (Q : Matrix (Fin k) (Fin k) ℝ)
      (R : Matrix (Fin k) (Fin H.card) ℝ), (selectedCols A H).IsColPivotedQR π Q R :=
  Matrix.exists_colPivoted_qr (selectedCols A H)

/-- Refine the sampled panel using the basis selected by PaperLib's
maximum-volume rule on that panel. -/
noncomputable def hybridRefinedSet {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) : Finset (Fin n) :=
  PaperLib.Matrix.maxVolCols A H

theorem hybridRefinedSet_subset {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) : hybridRefinedSet A H ⊆ H :=
  PaperLib.Matrix.maxVolCols_subset A H

theorem hybridRefinedSet_interpolation {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {H : Finset (Fin n)} {j : Fin n} (hj : j ∈ H) :
    ∃ c : hybridRefinedSet A H → ℝ,
      (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : hybridRefinedSet A H, c i • A.col i.1 :=
  PaperLib.Matrix.exists_linComb_abs_le_one_of_maxVolCols A hj

/-- The squared energy of the transpose of the sampled panel on a row vector. -/
def retainedTransposeEnergy {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) (y : Fin k → ℝ) : ℝ :=
  ∑ j ∈ H, (y ⬝ᵥ A.col j) ^ 2

/-- Any coefficient certificate transfers the panel energy bound. A local
exchange algorithm can supply this certificate without global maximization. -/
theorem retainedTransposeEnergy_le_of_relaxed {k n : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) {H J : Finset (Fin n)} (hJH : J ⊆ H)
    (hinterp : ∀ j ∈ H, ∃ c : J → ℝ,
      (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (y : Fin k → ℝ) :
    retainedTransposeEnergy A H y ≤
      (1 + (J.card : ℝ) * ((H.card - J.card : ℕ) : ℝ) * f ^ 2) *
        vecEnergy ((selectedCols A J)ᵀ *ᵥ y) := by
  classical
  let e := J.orderIsoOfFin rfl
  let v := (selectedCols A J)ᵀ *ᵥ y
  let score := fun j => y ⬝ᵥ A.col j
  have hentry (i : Fin J.card) : score (e i) = v i := by
    change y ⬝ᵥ A.col (e i) = ((selectedCols A J)ᵀ *ᵥ y) i
    simp only [mulVec, selectedCols, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.col,
      id_eq, dotProduct_comm]
    rfl
  have hcore : ∑ j ∈ J, score j ^ 2 = vecEnergy v := by
    calc
      _ = ∑ j ∈ (univ : Finset (Fin J.card)).image (J.orderEmbOfFin rfl), score j ^ 2 :=
        congrArg (fun S => ∑ j ∈ S, score j ^ 2) (image_orderEmbOfFin_univ J rfl).symm
      _ = _ := by
        rw [sum_image (J.orderEmbOfFin rfl).injective.injOn]
        unfold vecEnergy
        exact sum_congr rfl fun i _ => congrArg (· ^ 2) (hentry i)
  have hbound (j : Fin n) (hj : j ∈ H) : score j ^ 2 ≤ (J.card : ℝ) * f ^ 2 * vecEnergy v := by
    obtain ⟨c, hc, hcomb⟩ := hinterp j hj
    let w : Fin J.card → ℝ := fun i => c (e i)
    have hf : score j = w ⬝ᵥ v := by
      change y ⬝ᵥ A.col j = _
      rw [hcomb, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      rw [← e.toEquiv.sum_comp]
      simp only [← hentry, score, w, dotProduct]
      rfl
    have hw : vecEnergy w ≤ (J.card : ℝ) * f ^ 2 := by
      calc
        vecEnergy w ≤ ∑ _i : Fin J.card, f ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc (e i)) 2
        _ = _ := by simp
    rw [hf]
    exact (energy_cauchy w v).trans (mul_le_mul_of_nonneg_right hw (vecEnergy_nonneg v))
  have hrest : ∑ j ∈ H \ J, score j ^ 2 ≤
      ((H.card - J.card : ℕ) : ℝ) * ((J.card : ℝ) * f ^ 2 * vecEnergy v) := by
    calc
      _ ≤ ∑ _j ∈ H \ J, (J.card : ℝ) * f ^ 2 * vecEnergy v :=
        sum_le_sum fun j hj => hbound j (mem_sdiff.mp hj).1
      _ = _ := by simp [card_sdiff_of_subset hJH, nsmul_eq_mul]
  change ∑ j ∈ H, score j ^ 2 ≤ (1 + (J.card : ℝ) * ((H.card - J.card : ℕ) : ℝ) * f ^ 2) * vecEnergy v
  rw [← sum_sdiff hJH, hcore]
  linarith

theorem retainedTransposeEnergy_le_of_interpolation {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {H J : Finset (Fin n)} (hJH : J ⊆ H)
    (hinterp : ∀ j ∈ H, ∃ c : J → ℝ,
      (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (y : Fin k → ℝ) :
    retainedTransposeEnergy A H y ≤
      (1 + (J.card : ℝ) * ((H.card - J.card : ℕ) : ℝ)) *
        vecEnergy ((selectedCols A J)ᵀ *ᵥ y) := by
  simpa using retainedTransposeEnergy_le_of_relaxed (f := 1) A hJH hinterp y

theorem hybridRefinedSet_transpose_energy {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) (y : Fin k → ℝ) :
    retainedTransposeEnergy A H y ≤
      (1 + ((hybridRefinedSet A H).card : ℝ) *
        ((H.card - (hybridRefinedSet A H).card : ℕ) : ℝ)) *
        vecEnergy ((selectedCols A (hybridRefinedSet A H))ᵀ *ᵥ y) :=
  retainedTransposeEnergy_le_of_interpolation A (hybridRefinedSet_subset A H)
    (fun _ hj => hybridRefinedSet_interpolation A hj) y

/-- A certified lower bound for the sampled panel transfers to its
maximum-volume refinement with an explicit loss in squared energy. -/
theorem hybridRefinedSet_panel_lower {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) (γ : ℝ)
    (hpanel : ∀ y : Fin k → ℝ, γ * vecEnergy y ≤ retainedTransposeEnergy A H y)
    (hfull : (A.submatrix id ((↑) : H → Fin n)).rank = k)
    (y : Fin k → ℝ) :
    γ * vecEnergy y ≤ (1 + (k : ℝ) * ((H.card - k : ℕ) : ℝ)) *
      vecEnergy ((selectedCols A (hybridRefinedSet A H))ᵀ *ᵥ y) := by
  have hc : (hybridRefinedSet A H).card = k :=
    (PaperLib.Matrix.card_maxVolCols A H).trans hfull
  have hfactor : (1 + ((hybridRefinedSet A H).card : ℝ) *
      ((H.card - (hybridRefinedSet A H).card : ℕ) : ℝ)) =
      1 + (k : ℝ) * ((H.card - k : ℕ) : ℝ) := by rw [hc]
  exact (hpanel y).trans (hfactor ▸ hybridRefinedSet_transpose_energy A H y)

private theorem retainedTransposeEnergy_mono {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {J H : Finset (Fin n)} (hJH : J ⊆ H)
    (y : Fin k → ℝ) : retainedTransposeEnergy A J y ≤ retainedTransposeEnergy A H y :=
  sum_le_sum_of_subset_of_nonneg hJH (fun j _ _ => sq_nonneg (y ⬝ᵥ A.col j))

private theorem basis_transpose_energy_eq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (J : Finset (Fin n)) (hJ : J.card = k) (y : Fin k → ℝ) :
    vecEnergy ((colsSubmatrix A J hJ)ᵀ *ᵥ y) = retainedTransposeEnergy A J y := by
  unfold retainedTransposeEnergy vecEnergy
  calc
    _ = ∑ j : Fin k, (y ⬝ᵥ A.col (J.orderEmbOfFin hJ j)) ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [dotProduct_comm]
      rfl
    _ = ∑ j ∈ (univ : Finset (Fin k)).image (J.orderEmbOfFin hJ), (y ⬝ᵥ A.col j) ^ 2 := by
      rw [sum_image (J.orderEmbOfFin hJ).injective.injOn]
    _ = _ := by rw [image_orderEmbOfFin_univ]

private theorem basis_transpose_energy_of_invTrace {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {J : Finset (Fin n)} (hJ : J.card = k)
    {t : ℝ} (hGood : actualInvTraceGood A t J) (y : Fin k → ℝ) :
    vecEnergy y ≤ t * retainedTransposeEnergy A J y := by
  let B := colsSubmatrix A J hJ
  have hdet : B.det ≠ 0 := by
    intro h
    apply hGood.1
    rw [← volumeWeight_eq_selectedColGram_det A hJ, volumeWeight_eq A hJ,
      show (colsSubmatrix A J hJ).det = 0 from h, zero_pow (by decide)]
  have hcast : selectedColGramCast A J hJ = Bᵀ * B := by
    ext i j
    simp [selectedColGramCast_apply, B, SelectedSquare, Matrix.mul_apply]
  have htrace : ((Bᵀ * B)⁻¹).trace ≤ t := by
    rw [← hcast, selectedColGramCast_inv_trace A J hJ hGood.1]
    exact hGood.2
  have hNN : B⁻¹ * (B⁻¹)ᵀ = (Bᵀ * B)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hInv : (B⁻¹)ᵀ *ᵥ (Bᵀ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv B hdet.isUnit, Matrix.transpose_one, Matrix.one_mulVec]
  have h := vecEnergy_mulVec_le_frob (B⁻¹)ᵀ (Bᵀ *ᵥ y)
  rw [hInv, Matrix.transpose_transpose, hNN] at h
  exact h.trans ((mul_le_mul_of_nonneg_right htrace (vecEnergy_nonneg _)).trans_eq
    (congrArg (t * ·) (basis_transpose_energy_eq A J hJ y)))

open Classical in
/-- The stopped panel inherits a lower bound on its squared least singular
value from the square-volume law. -/
theorem reverse_stopped_panel_good_mass {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
        (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y),
      reverseEndpointMass A (n - m) univ H := by
  classical
  intro t
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity
  let good := fun H : Finset (Fin n) =>
    ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y
  have hmono ⦃J H⦄ (hJH : J ⊆ H) (hJ : good J) : good H :=
    fun y => (hJ y).trans (mul_le_mul_of_nonneg_left (retainedTransposeEnergy_mono A hJH y) ht)
  have hsub :
      (((univ : Finset (Fin n)).powersetCard k).filter (actualInvTraceGood A t)) ⊆
        (((univ : Finset (Fin n)).powersetCard k).filter good) := by
    intro J hJ
    obtain ⟨hcard, hgood⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨hcard, basis_transpose_energy_of_invTrace A (mem_powersetCard.mp hcard).2 hgood⟩
  exact (actual_inv_trace_good_mass A hA hδ).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => volumeWeight_nonneg A J)).trans
      (reverse_stopped_volume_good_mass_mono A hA hkm hmn good hmono))

private theorem retained_rank_eq_of_pos {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (H : Finset (Fin n)) (hH : 0 < retainedVolume A H) :
    (A.submatrix id ((↑) : H → Fin n)).rank = k := by
  let X := A.submatrix id ((↑) : H → Fin n)
  have hGram : X * Xᵀ = retainedGram A H := by
    ext i j
    change (∑ t : H, A i t * A j t) = ∑ t ∈ H, A i t * A j t
    exact Finset.sum_attach H (fun t => A i t * A j t)
  have hdet : (X * Xᵀ).det ≠ 0 := by
    rw [hGram, ← retainedVolume_eq_det_gram]
    exact hH.ne'
  rw [← Matrix.rank_self_mul_transpose X]
  have hfull : k ≤ (X * Xᵀ).rank :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := X * Xᵀ) (p := k)).mpr
      ⟨Function.Embedding.refl _, Function.Embedding.refl _, hdet⟩
  exact le_antisymm (by simpa only [Fintype.card_fin] using (X * Xᵀ).rank_le_card_height) hfull

private theorem reverseEndpointMass_nonneg' {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (r : ℕ) (S H : Finset (Fin n)) : 0 ≤ reverseEndpointMass A r S H := by
  induction r generalizing S with
  | zero => unfold reverseEndpointMass; split_ifs <;> norm_num
  | succ r ih =>
    exact sum_nonneg fun j _ => mul_nonneg (reverseDeleteProb_nonneg A S j) (ih _)

open Classical in
/-- The stopped-panel bound applies to any coefficient-certified refinement.
Panels on which refinement fails are charged at their exact endpoint mass. -/
theorem certified_refinement_of_panel_mass {k n m : ℕ} {f t : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ)
    (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (ht : 0 ≤ t)
    (hpanelMass : 1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y),
      reverseEndpointMass A (n-m) univ H) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H := by
  classical
  intro panels w
  apply sub_le_iff_le_add.mpr
  refine hpanelMass.trans ?_
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_le_sum fun H hH => ?_
  have hc : H.card = m := (mem_powersetCard.mp hH).2
  have hw : 0 ≤ w H := reverseEndpointMass_nonneg' A (n - m) univ H
  change (if ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y
    then w H else 0) ≤ _
  cases hs : select H with
  | none =>
    simp only [ite_false, ite_true, zero_add]
    split_ifs <;> first | exact le_rfl | exact hw
  | some J =>
    obtain ⟨hJ, hsub, hinterp⟩ := hcert hc hs
    simp only [reduceCtorEq, ite_false, add_zero]
    by_cases hg : ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y
    · have hgood (y : Fin k → ℝ) :
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y) := by
        have hpanel := retainedTransposeEnergy_le_of_relaxed A hsub hinterp y
        have hfactor : 1 + (J.card : ℝ) * ((H.card - J.card : ℕ) : ℝ) * f ^ 2 =
            1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2 := by rw [hJ, hc]
        rw [hfactor] at hpanel
        exact (hg y).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpanel ht)
      rw [ite_eq_left hg, ite_eq_left hgood]
    · rw [ite_eq_right hg]
      split_ifs <;> first | exact hw | exact le_rfl

open Classical in
theorem certified_refinement_good_mass {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H := by
  simpa using certified_refinement_of_panel_mass (f := 1) A select hcert
    (by positivity) (reverse_stopped_panel_good_mass A hA hkm hmn hδ)

open Classical in
/-- Sampling a panel and refining by maximum volume has a polynomial
inverse-energy guarantee on the Gram of the retained square block. -/
theorem hybrid_volume_refinement_good_mass {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
        (fun H => (hybridRefinedSet A H).card = k ∧
          ∀ y : Fin k → ℝ,
            vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
              vecEnergy ((selectedCols A (hybridRefinedSet A H))ᵀ *ᵥ y)),
      reverseEndpointMass A (n - m) univ H := by
  classical
  intro t
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have h : 1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y),
      reverseEndpointMass A (n - m) univ H :=
    reverse_stopped_panel_good_mass A hA hkm hmn hδ
  refine h.trans ?_
  simp only [Finset.sum_filter]
  refine sum_le_sum fun H hH => ?_
  by_cases hZero : reverseEndpointMass A (n - m) univ H = 0
  · simp [hZero]
  · let w := reverseEndpointMass A (n - m) univ H
    have hw : 0 ≤ w := reverseEndpointMass_nonneg' A (n - m) univ H
    have hc := (mem_powersetCard.mp hH).2
    have hvol : 0 < retainedVolume A H := by
      by_contra hbad
      have hz := le_antisymm (le_of_not_gt hbad) (retainedVolume_nonneg A _)
      exact hZero (by simp [reverse_stopped_volume_law A hA hkm hmn, hc, hz])
    have hRank := retained_rank_eq_of_pos A H hvol
    by_cases hg : ∀ y : Fin k → ℝ, vecEnergy y ≤ t * retainedTransposeEnergy A H y
    · have hCard : (hybridRefinedSet A H).card = k := (PaperLib.Matrix.card_maxVolCols A H).trans hRank
      have henergy (y : Fin k → ℝ) : vecEnergy y ≤
          (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
            vecEnergy ((selectedCols A (hybridRefinedSet A H))ᵀ *ᵥ y) := by
        -- Apply the refinement estimate to the panel energy, and then multiply by t.
        have href := hybridRefinedSet_transpose_energy A H y
        have hcast : (1 + ((hybridRefinedSet A H).card : ℝ) *
            ((H.card - (hybridRefinedSet A H).card : ℕ) : ℝ)) =
              1 + (k : ℝ) * ((m - k : ℕ) : ℝ) := by rw [hCard, hc]
        rw [hcast] at href
        exact (hg y).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left href ht)
      rw [ite_eq_left hg, ite_eq_left (And.intro hCard henergy)]
    · rw [ite_eq_right hg]
      split_ifs <;> first | exact hw | exact le_rfl

/-- Taking the full panel specializes the hybrid to deterministic
maximum-volume selection and retains a polynomial worst-case bound. -/
theorem hybrid_full_panel_inverse_energy {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (y : Fin k → ℝ) :
    vecEnergy y ≤ (1 + (k : ℝ) * ((n - k : ℕ) : ℝ)) *
      vecEnergy ((selectedCols A (hybridRefinedSet A univ))ᵀ *ᵥ y) := by
  have hRank := retained_rank_eq_of_pos A univ (by rw [retainedVolume_univ A hA]; exact zero_lt_one)
  have henergy (z : Fin k → ℝ) : retainedTransposeEnergy A univ z = vecEnergy z := by
    calc
      _ = vecEnergy (Aᵀ *ᵥ z) := by
        unfold retainedTransposeEnergy vecEnergy
        refine sum_congr rfl fun j _ => ?_
        rw [dotProduct_comm]
        rfl
      _ = _ := by
        rw [vecEnergy_eq_dot, vecEnergy_eq_dot, dotProduct_mulVec, ← mulVec_transpose,
          transpose_transpose, Matrix.mulVec_mulVec, show A * Aᵀ = 1 from hA, Matrix.one_mulVec]
  have hp (z : Fin k → ℝ) : 1 * vecEnergy z ≤ retainedTransposeEnergy A univ z := by
    rw [henergy, one_mul]
  simpa only [one_mul, card_univ, Fintype.card_fin] using
    hybridRefinedSet_panel_lower A univ 1 hp hRank y

/-- With a full sampled panel, the unique maximum-volume pivot fixes a
least-squares coefficient different from the full-design coefficient. -/
theorem hybrid_oneRow_bias_witness :
    let a : Fin 2 → ℚ := ![3 / 5, 4 / 5]
    let y : Fin 2 → ℚ := ![1, 0]
    (∑ j, a j ^ 2) = 1 ∧ |a 0| < |a 1| ∧
      y 1 / a 1 = 0 ∧ (∑ j, a j * y j) = 3 / 5 := by
  norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The refined one-row estimator can exceed the pure size-one volume
bound of twice the optimal squared residual. -/
theorem hybrid_oneRow_residual_witness :
    let a : Fin 3 → ℚ := ![3 / 5, 16 / 25, 12 / 25]
    let y : Fin 3 → ℚ := fun j => (if j = 1 then 1 else 0) - a 1 * a j
    let best := ∑ j, a j * y j
    let refined := y 1 / a 1
    (∑ j, a j ^ 2) = 1 ∧ |a 0| < |a 1| ∧ |a 2| < |a 1| ∧
      2 * (∑ j, (a j * best - y j) ^ 2) < ∑ j, (a j * refined - y j) ^ 2 := by
  norm_num [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- A proper oversampled panel can have positive mass while every column
in it is arbitrarily small, even when the full frame is Parseval. -/
theorem exists_small_positive_stopped_panel (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Matrix (Fin 1) (Fin 3) ℝ,
      OrthogonalRows A ∧
      0 < reverseEndpointMass A 1 univ ({0, 1} : Finset (Fin 3)) ∧
      ∀ j ∈ ({0, 1} : Finset (Fin 3)), |A 0 j| < ε := by
  let t := ε / 4
  let d := 1 + 2 * t ^ 2
  let s := 2 * t / d
  let c := (1 - 2 * t ^ 2) / d
  let A : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => ![s, s, c] j
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 < s := by dsimp [s, t]; positivity
  have hA : OrthogonalRows A := by
    change A * Aᵀ = 1
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change s * s + s * s + c * c = 1
    dsimp only [s, c]
    field_simp [hd.ne']
    dsimp [d]
    ring
  refine ⟨A, hA, ?_, ?_⟩
  · have hvol : retainedVolume A ({0, 1} : Finset (Fin 3)) = s * s + s * s := by
      rw [retainedVolume_eq_det_gram, Matrix.det_unique]
      norm_num [retainedGram, A]
    have h := reverse_stopped_volume_law (m := 2) A hA (by decide) (by decide) {0, 1}
    change reverseEndpointMass A 1 univ _ = _ at h
    rw [h]
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    simp only [hcard, ite_true, hvol]
    rw [stoppedVolumeFactor_eq_inv_choose (by decide : 1 ≤ 2)]
    norm_num
    positivity
  · intro j hj
    have hlt : s < ε := by
      dsimp [s]
      rw [div_lt_iff₀ hd]
      have hn : 0 ≤ ε * (2 * t ^ 2) := by positivity
      dsimp [d, t] at *
      nlinarith
    fin_cases j <;> simp_all [A, abs_of_pos hs]

end StructuredColumnSelection
