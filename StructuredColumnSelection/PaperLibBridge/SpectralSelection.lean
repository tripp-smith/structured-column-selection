import StructuredColumnSelection.InvSpectralBound
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.LEnsemble

namespace StructuredColumnSelection

open Finset Matrix Function
open scoped Matrix

/-- All nonzero maximal column minors have the same absolute determinant.
Allowing repeated indices includes their zero minors automatically. -/
def EqualVolumeBases {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ J L : Fin k → Fin n, (A.submatrix id J).det ≠ 0 →
    (A.submatrix id L).det ≠ 0 → |(A.submatrix id J).det| = |(A.submatrix id L).det|

theorem equalVolumeBases_of_totallyUnimodular {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    (h : A.IsTotallyUnimodular) : EqualVolumeBases A := by
  have habs (J : Fin k → Fin n) (hJ : (A.submatrix id J).det ≠ 0) :
      |(A.submatrix id J).det| = 1 := by
    obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff A).mp h k id J
    rw [← hs] at hJ ⊢
    cases s <;> norm_num at *
  intro J L hJ hL
  rw [habs J hJ, habs L hL]

/-- A common change of row coordinates scales every maximal minor by the
same factor. This applies in particular to a full-rank row whitening. -/
theorem EqualVolumeBases.mul_left {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    (h : EqualVolumeBases A) (T : Matrix (Fin k) (Fin k) ℝ) : EqualVolumeBases (T * A) := by
  have hsub (J : Fin k → Fin n) : (T * A).submatrix id J = T * A.submatrix id J := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  intro J L hJ hL
  rw [hsub, Matrix.det_mul] at hJ hL
  rw [hsub, hsub, Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul,
    h J L (right_ne_zero_of_mul hJ) (right_ne_zero_of_mul hL)]

/-- One-column Cramer exchanges apply to any maximizing basis, including
ties between different maximizing bases. -/
theorem abs_inv_mul_entry_le_one_of_max_minor {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (J : Fin k → Fin n) (hdet : (A.submatrix id J).det ≠ 0)
    (hmax : ∀ L : Fin k → Fin n, |(A.submatrix id L).det| ≤ |(A.submatrix id J).det|)
    (i : Fin k) (j : Fin n) : |((A.submatrix id J)⁻¹ * A) i j| ≤ 1 := by
  let B := A.submatrix id J
  have hex : B.updateCol i (A.col j) = A.submatrix id (Function.update J i j) := by
    ext a b
    by_cases hb : b = i <;> simp [hb, B, Matrix.updateCol, Function.update, Matrix.col, Matrix.submatrix_apply]
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B (A.col j) hdet.isUnit) i
  have hratio : B.det * (B⁻¹ * A) i j = (A.submatrix id (Function.update J i j)).det := by
    rw [Matrix.cramer_apply, hex] at hcr
    exact hcr
  have hle := hmax (Function.update J i j)
  rw [← hratio, abs_mul] at hle
  exact (le_of_mul_le_mul_left (by simpa [B] using hle : |B.det| * |(B⁻¹ * A) i j| ≤ |B.det| * 1)
    (abs_pos.mpr hdet))

theorem maxMinor_inv_trace_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (J : Finset (Fin n)) (hJ : J.card = k)
    (hdet : (colsSubmatrix A J hJ).det ≠ 0)
    (hmax : ∀ L : Fin k → Fin n, |(A.submatrix id L).det| ≤ |(colsSubmatrix A J hJ).det|) :
    (((colsSubmatrix A J hJ)ᵀ * colsSubmatrix A J hJ)⁻¹).trace ≤
      (k : ℝ) + k * (n - k : ℕ) := by
  classical
  let e := J.orderEmbOfFin hJ
  let B := colsSubmatrix A J hJ
  let C := B⁻¹ * A
  have hB : IsUnit B.det := hdet.isUnit
  have hgram : (Bᵀ * B)⁻¹ = C * Cᵀ := by
    rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
    change B⁻¹ * B⁻¹ᵀ = (B⁻¹ * A) * (B⁻¹ * A)ᵀ
    rw [transpose_mul]
    calc
      _ = B⁻¹ * (A * Aᵀ) * B⁻¹ᵀ := by rw [show A * Aᵀ = 1 from hA, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hchosen (i l : Fin k) : C i (e l) = (1 : Matrix (Fin k) (Fin k) ℝ) i l := by
    change (B⁻¹ * B) i l = _
    rw [Matrix.nonsing_inv_mul B hB]
  let energy (j : Fin n) := ∑ i : Fin k, C i j ^ 2
  have hsum (j : Fin n) : energy j ≤ k := by
    simpa [energy] using Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) =>
      calc
        C i j ^ 2 = |C i j| ^ 2 := (sq_abs _).symm
        _ ≤ 1 := by
          have h : |C i j| ≤ 1 := abs_inv_mul_entry_le_one_of_max_minor A e hdet hmax i j
          nlinarith [abs_nonneg (C i j), mul_nonneg (abs_nonneg (C i j)) (sub_nonneg.mpr h)])
  have hchosen_sum : ∑ j ∈ J, energy j = k := by
    have himg : (univ : Finset (Fin k)).image e = J := image_orderEmbOfFin_univ J hJ
    rw [← himg, sum_image e.injective.injOn]
    simp [energy, hchosen, Matrix.one_apply]
  have hrest : ∑ j ∈ (univ : Finset (Fin n)) \ J, energy j ≤ (n - k : ℕ) * (k : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ (univ : Finset (Fin n)) \ J, (k : ℝ) :=
        sum_le_sum fun j _ => hsum j
      _ = _ := by simp [card_sdiff_of_subset (subset_univ J), hJ, nsmul_eq_mul]
  rw [hgram]
  have htrace : (C * Cᵀ).trace = ∑ j : Fin n, energy j := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, energy, pow_two]
  rw [htrace, ← sum_sdiff (subset_univ J), hchosen_sum]
  linarith

/-- Every maximum-volume basis of an orthogonal-row frame obeys the
squared inverse-energy bound. -/
theorem maxMinor_inverse_energy_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (J : Finset (Fin n)) (hJ : J.card = k)
    (hG : (selectedColGram A J).det ≠ 0)
    (hmax : ∀ L : Fin k → Fin n, |(A.submatrix id L).det| ≤ |(colsSubmatrix A J hJ).det|)
    (x : Fin J.card → ℝ) :
    vecEnergy x ≤ (1 + (k : ℝ) * (n - k : ℕ)) * vecEnergy (selectedCols A J *ᵥ x) := by
  have hdet : (colsSubmatrix A J hJ).det ≠ 0 := by
    intro h
    apply hG
    rw [← volumeWeight_eq_selectedColGram_det A hJ, volumeWeight_eq A hJ, h]
    simp
  have htrace := maxMinor_inv_trace_le A hA J hJ hdet hmax
  have hcast : selectedColGramCast A J hJ = (colsSubmatrix A J hJ)ᵀ * colsSubmatrix A J hJ := by
    ext i j
    simp [selectedColGramCast_apply, colsSubmatrix, Matrix.mul_apply]
  rw [← hcast, selectedColGramCast_inv_trace A J hJ hG] at htrace
  have henergy := selectedCols_energy_le_shifted_trace A hA J hG x
  rw [mul_comm (vecEnergy (selectedCols A J *ᵥ x))] at henergy
  refine henergy.trans (mul_le_mul_of_nonneg_right ?_ (vecEnergy_nonneg _))
  have hcard : (J.card : ℝ) = k := congrArg Nat.cast hJ
  linarith

theorem cpqr_inverse_energy_le_of_equalVolumeBases {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (heq : EqualVolumeBases A)
    (x : Fin (cpqrSet A).card → ℝ) :
    vecEnergy x ≤ (1 + (k : ℝ) * (n - k : ℕ)) *
      vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) := by
  let J := cpqrSet A
  have hJ : J.card = k := cpqrSet_card_eq A hA
  have hG : (selectedColGram A J).det ≠ 0 := cpqrSet_gram_det_ne_zero A hA
  have hdet : (colsSubmatrix A J hJ).det ≠ 0 := by
    intro h
    apply hG
    rw [← volumeWeight_eq_selectedColGram_det A hJ, volumeWeight_eq A hJ, h]
    simp
  have hmax (L : Fin k → Fin n) : |(A.submatrix id L).det| ≤ |(colsSubmatrix A J hJ).det| := by
    by_cases hL : (A.submatrix id L).det = 0
    · simp [hL]
    · exact (heq L (J.orderEmbOfFin hJ) hL hdet).le
  exact maxMinor_inverse_energy_le A hA J hJ hG hmax x

private def duplicatedIdentityOnesIndex (k : ℕ) :
    ((Fin k ⊕ Fin 1) ⊕ (Fin k ⊕ Fin 1)) ≃ Fin ((k + 1) + (k + 1)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- The two copies of `[I | 1]` have unbounded rank and codimension. -/
def duplicatedIdentityOnes (k : ℕ) : Matrix (Fin k) (Fin ((k + 1) + (k + 1))) ℝ :=
  let base := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℝ)
    (Matrix.of (fun (_ : Fin k) (_ : Fin 1) => (1 : ℝ)))
  base.submatrix id (Sum.elim id id ∘ (duplicatedIdentityOnesIndex k).symm)

theorem duplicatedIdentityOnes_isTotallyUnimodular (k : ℕ) :
    (duplicatedIdentityOnes k).IsTotallyUnimodular := by
  have hones : (Matrix.of (fun (_ : Fin k) (_ : Fin 1) => (1 : ℝ))).IsTotallyUnimodular := by
    intro p f g _ hg
    have hp : p ≤ 1 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
    interval_cases p
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp [Matrix.det_unique]⟩
  exact hones.one_fromCols.submatrix _ _

theorem row_whitening_preserves_equalVolumeBases {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ} (hM : M.IsTotallyUnimodular)
    (W : Matrix (Fin k) (Fin k) ℝ) :
    EqualVolumeBases (W * M) :=
  (equalVolumeBases_of_totallyUnimodular hM).mul_left W

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_rowWhitening {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : (A * Aᵀ).det ≠ 0) :
    ∃ W : Matrix (Fin k) (Fin k) ℝ, W.det ≠ 0 ∧ OrthogonalRows (W * A) := by
  let G := A * Aᵀ
  let R := CFC.sqrt G
  have hg : 0 ≤ G := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa [G, real_conjTranspose] using Matrix.posSemidef_self_mul_conjTranspose A
  have hr : R * R = G := CFC.sqrt_mul_sqrt_self G hg
  have hrT : Rᵀ = R := by
    rw [← real_conjTranspose]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).1
  have hR : R.det ≠ 0 := by
    intro h
    apply hA
    change G.det = 0
    rw [← hr, Matrix.det_mul, h, zero_mul]
  refine ⟨R⁻¹, ?_, ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_det R hR.isUnit).ne_zero
  · have hInvT : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hrT]
    change (R⁻¹ * A) * (R⁻¹ * A)ᵀ = 1
    rw [Matrix.transpose_mul, hInvT]
    calc
      _ = R⁻¹ * G * R⁻¹ := by simp only [G, Matrix.mul_assoc]
      _ = 1 := by rw [← hr, ← Matrix.mul_assoc R⁻¹ R R,
          Matrix.nonsing_inv_mul R hR.isUnit, Matrix.one_mul, Matrix.mul_nonsing_inv R hR.isUnit]

theorem duplicatedIdentityOnes_full_rank (k : ℕ) :
    ((duplicatedIdentityOnes k) * (duplicatedIdentityOnes k)ᵀ).det ≠ 0 := by
  let A := duplicatedIdentityOnes k
  let J : Fin k → Fin ((k + 1) + (k + 1)) :=
    fun i => duplicatedIdentityOnesIndex k (Sum.inl (Sum.inl i))
  have hJ : J.Injective :=
    (duplicatedIdentityOnesIndex k).injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  have hsub : A.submatrix id J = 1 := by
    ext i j
    simp [A, J, duplicatedIdentityOnes, duplicatedIdentityOnesIndex, Matrix.submatrix_apply]
  have hA : A.rank = k := by
    have hge : k ≤ A.rank := by
      apply (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := A) (p := k)).mpr
      refine ⟨Function.Embedding.refl _, ⟨J, hJ⟩, ?_⟩
      change (A.submatrix id J).det ≠ 0
      rw [hsub, Matrix.det_one]
      exact one_ne_zero
    exact le_antisymm (by simpa using A.rank_le_card_height) hge
  simpa only [Matrix.transpose_transpose] using
    (PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq
      (X := Aᵀ) (by simpa only [Matrix.rank_transpose, Fintype.card_fin] using hA)).ne'

/-- For every rank at least two, the equal-volume class contains a frame
of twice the rank plus two columns and a singular maximal column subset. -/
theorem exists_equalVolumeRows_with_singular_minor (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Matrix (Fin k) (Fin ((k + 1) + (k + 1))) ℝ,
      OrthogonalRows A ∧ EqualVolumeBases A ∧
      ∃ e : Fin k ↪ Fin ((k + 1) + (k + 1)), (A.submatrix id e).det = 0 := by
  let M := duplicatedIdentityOnes k
  obtain ⟨W, _, hW⟩ := exists_rowWhitening M (duplicatedIdentityOnes_full_rank k)
  refine ⟨W * M, hW, row_whitening_preserves_equalVolumeBases
    (duplicatedIdentityOnes_isTotallyUnimodular k) W, ?_⟩
  let : NeZero k := ⟨by omega⟩
  have h01 : (0 : Fin k) ≠ 1 := by
    intro h
    have hi := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < k by omega)] at hi
  let g : Fin k → (Fin k ⊕ Fin 1) ⊕ (Fin k ⊕ Fin 1) :=
    fun i => if i = 1 then Sum.inr (Sum.inl 0) else Sum.inl (Sum.inl i)
  have hg : g.Injective := by
    intro i j h
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp_all [g]
  let e : Fin k ↪ Fin ((k + 1) + (k + 1)) :=
    ⟨duplicatedIdentityOnesIndex k ∘ g, (duplicatedIdentityOnesIndex k).injective.comp hg⟩
  refine ⟨e, Matrix.det_zero_of_column_eq h01 ?_⟩
  intro i
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change M j (duplicatedIdentityOnesIndex k (g 0)) =
    M j (duplicatedIdentityOnesIndex k (g 1))
  simp [M, g, h01, duplicatedIdentityOnes, Matrix.submatrix_apply]

end StructuredColumnSelection
