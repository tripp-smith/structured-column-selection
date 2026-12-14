import StructuredColumnSelection.VolumeWeights
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace StructuredColumnSelection
open Finset Matrix Function

variable {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)

/-- Keep the replaced column in its slot. Sorting does not affect volume. -/
def CoefficientSwap (f : ℝ) (J L : Fin k → Fin n) : Prop :=
  ∃ i j, f < |((A.submatrix id J)⁻¹ * A) i j| ∧ L = Function.update J i j

theorem swap_growth {J L : Fin k → Fin n} {f : ℝ}
    (hJ : (A.submatrix id J).det ≠ 0) (hs : CoefficientSwap A f J L) :
    |(A.submatrix id J).det| * f < |(A.submatrix id L).det| := by
  obtain ⟨i, j, h, rfl⟩ := hs
  let B := A.submatrix id J
  have hex : B.updateCol i (A.col j) = A.submatrix id (Function.update J i j) := by
    ext a b
    by_cases hb : b = i <;>
      simp [hb, B, Matrix.updateCol, Function.update, Matrix.col, Matrix.submatrix_apply]
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B (A.col j) hJ.isUnit) i
  rw [Matrix.cramer_apply, hex] at hcr
  have he : B.det * (B⁻¹ * A) i j = (A.submatrix id (Function.update J i j)).det := hcr
  rw [← he, abs_mul]
  exact mul_lt_mul_of_pos_left h (abs_pos.mpr hJ)

lemma basis_abs_det_sorted (J : Fin k → Fin n) (hj : Injective J) :
    |(A.submatrix id J).det| =
      |(colsSubmatrix A (univ.image J) (card_image_univ hj)).det| := by
  let B := colsSubmatrix A (univ.image J) (card_image_univ hj)
  have he : A.submatrix id J = B.submatrix (Equiv.refl _) (imagePerm hj) := by
    ext i j
    exact congrArg (A i) (imagePerm_spec hj j).symm
  rw [he, Matrix.abs_det_submatrix_equiv_equiv]

/-- A run starts at any basis and may take any strict violating swap.
Bounds count accepted swaps, including the last successful swap before
the terminal certificate check. -/
theorem swap_run_bounds {s : ℕ} {f : ℝ} (hf : 1 ≤ f) (H : Finset (Fin n))
    (J : Fin (s+1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin s, CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    s + 1 ≤ H.card.choose k ∧
    |(A.submatrix id (J 0)).det| * f ^ s ≤ |(A.submatrix id (J (Fin.last s))).det| := by
  let v (t : Fin (s+1)) := |(A.submatrix id (J t)).det|
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have hb (t : Fin (s+1)) : 0 < v t ∧ v 0 * f ^ t.val ≤ v t := by
    induction t using Fin.induction with
    | zero => exact ⟨abs_pos.mpr hstart, by simp⟩
    | succ t ih =>
      have hg : v t.castSucc * f < v t.succ :=
        swap_growth A (abs_pos.mp ih.1) (hstep t)
      refine ⟨(mul_pos ih.1 hf0).trans hg, ?_⟩
      rw [Fin.val_succ, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih.2 hf0.le).trans hg.le
  have hm : StrictMono v := by
    refine Fin.strictMono_iff_lt_succ.mpr fun t => ?_
    have hp := (hb t.castSucc).1
    exact (le_mul_of_one_le_right hp.le hf).trans_lt
      (swap_growth A (abs_pos.mp hp) (hstep t))
  have hinj (t) : Injective (J t) := by
    intro i j he
    by_contra hne
    apply abs_pos.mp (hb t).1
    exact Matrix.det_zero_of_column_eq hne fun r => congrArg (A r) he
  let S (t : Fin (s+1)) := univ.image (J t)
  have hS : Injective S := by
    intro i j he
    apply hm.injective
    unfold v
    rw [basis_abs_det_sorted A _ (hinj i), basis_abs_det_sorted A _ (hinj j)]
    change |(colsSubmatrix A (S i) _).det| = |(colsSubmatrix A (S j) _).det|
    have hc (U V : Finset (Fin n)) (hU : U.card = k) (hV : V.card = k) (hUV : U = V) :
        |(colsSubmatrix A U hU).det| = |(colsSubmatrix A V hV).det| := by subst V; rfl
    exact hc _ _ _ _ he
  have hsub : univ.image S ⊆ H.powersetCard k := by
    intro T hT
    obtain ⟨t, _, rfl⟩ := mem_image.mp hT
    refine mem_powersetCard.mpr ⟨?_, card_image_univ (hinj t)⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hpanel t i
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hS, card_univ, Fintype.card_fin, card_powersetCard] at hc
  exact ⟨hc, (hb (Fin.last s)).2⟩

/-- If failure on a positive-volume panel would exhibit one more strict
swap after the budget, a sufficient budget makes that failure impossible.
The witness includes the proposed swap, so a final certificate check is free. -/
theorem swap_budget_suffices {B : ℕ} {f : ℝ} (hf : 1 ≤ f) (H : Finset (Fin n))
    (hcap : H.card.choose k - 1 ≤ B)
    (J : Fin (B + 1 + 1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin (B + 1), CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    False := by
  have hc := (swap_run_bounds A hf H J hpanel hstart hstep).1
  omega

/-- With a relaxed limit, any known upper bound on the final absolute
minor gives a logarithmic swap budget. -/
theorem swap_log_bound {s : ℕ} {f : ℝ} (hf : 1 < f) (H : Finset (Fin n))
    (J : Fin (s+1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin s, CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    (s : ℝ) ≤ Real.log (|(A.submatrix id (J (Fin.last s))).det| /
      |(A.submatrix id (J 0)).det|) / Real.log f := by
  have h := (swap_run_bounds A hf.le H J hpanel hstart hstep).2
  have hp : 0 < f := zero_lt_one.trans hf
  rw [le_div_iff₀ (Real.log_pos hf), ← Real.log_pow]
  exact Real.log_le_log (pow_pos hp s)
    ((le_div_iff₀ (abs_pos.mpr hstart)).mpr (by rwa [mul_comm]))

/-- A terminal solve supplies exactly the interpolation certificate used
in the probability theorem. Identity columns can be checked implicitly. -/
theorem terminal_interpolation {H J : Finset (Fin n)} (hJ : J.card = k)
    (hdet : (colsSubmatrix A J hJ).det ≠ 0) {f : ℝ}
    (hdone : ∀ j ∈ H, ∀ i, |((colsSubmatrix A J hJ)⁻¹ * A) i j| ≤ f) :
    ∀ j ∈ H, ∃ c : J → ℝ,
      (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1 := by
  intro j hj
  let B := colsSubmatrix A J hJ
  let e := (J.orderIsoOfFin hJ).toEquiv
  let c : J → ℝ := fun t => (B⁻¹ * A) (e.symm t) j
  refine ⟨c, fun i => hdone j hj (e.symm i), ?_⟩
  have he : B * (B⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
  rw [← e.sum_comp]
  ext r
  have hr := congrArg (fun M : Matrix (Fin k) (Fin n) ℝ => M r j) he.symm
  change A r j = (B * (B⁻¹ * A)) r j at hr
  rw [Matrix.mul_apply] at hr
  simp only [Matrix.col, Finset.sum_apply, Pi.smul_apply, c, Equiv.symm_apply_apply, smul_eq_mul]
  exact hr.trans (sum_congr rfl fun i _ => mul_comm _ _)

end StructuredColumnSelection
