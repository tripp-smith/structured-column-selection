import StructuredColumnSelection.CPQRVolume
import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR

namespace StructuredColumnSelection

open Finset Matrix
open scoped Matrix

/-- The unordered set underlying a PaperLib pivot prefix. -/
def paperlibPivotPrefix {t n : ℕ} (htn : t ≤ n) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n) :=
  univ.image (Matrix.pivotedRowEmbed htn π)

@[simp] theorem paperlibPivotPrefix_card {t n : ℕ} (htn : t ≤ n)
    (π : Equiv.Perm (Fin n)) : (paperlibPivotPrefix htn π).card = t := by
  simp [paperlibPivotPrefix, card_image_of_injective _ (Matrix.pivotedRowEmbed htn π).injective]

private noncomputable def pivotPrefixToSorted {t n : ℕ} (htn : t ≤ n)
    (π : Equiv.Perm (Fin n)) : Fin t ≃ Fin (paperlibPivotPrefix htn π).card :=
  (Equiv.ofBijective
    (fun j : Fin t => (⟨Matrix.pivotedRowEmbed htn π j, mem_image_of_mem _ (mem_univ j)⟩ :
      paperlibPivotPrefix htn π))
    ⟨fun _ _ h => (Matrix.pivotedRowEmbed htn π).injective (congrArg Subtype.val h),
      fun j => by
        obtain ⟨i, _, hi⟩ := mem_image.mp j.property
        exact ⟨i, Subtype.ext hi⟩⟩).trans
    ((paperlibPivotPrefix htn π).orderIsoOfFin rfl).toEquiv.symm

private lemma selectedCols_submatrix_pivotPrefixToSorted {k t n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (htn : t ≤ n) (π : Equiv.Perm (Fin n)) :
    (selectedCols A (paperlibPivotPrefix htn π)).submatrix id (pivotPrefixToSorted htn π) =
      A.submatrix id (Matrix.pivotedRowEmbed htn π) := by
  ext i j
  simp only [selectedCols, submatrix_apply, id_eq]
  congr 1
  change (((paperlibPivotPrefix htn π).orderIsoOfFin rfl)
    (pivotPrefixToSorted htn π j) : Fin n) = _
  simp [pivotPrefixToSorted]

/-- The squared determinant weight of a square pivot prefix is the product
of its squared PaperLib diagonal pivots. -/
theorem paperlibPivotPrefix_volume_eq_prod_sq {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) ℝ} {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin n) ℝ}
    (hQR : A.IsColPivotedQR π Q R) (hkn : k ≤ n) :
    volumeWeight A (paperlibPivotPrefix hkn π) =
      ∏ i : Fin k, (R i (Fin.castLE hkn i)) ^ 2 := by
  rw [volumeWeight_eq_selectedColGram_det A (paperlibPivotPrefix_card hkn π), selectedColGram]
  rw [← gram_det_reindex_equiv (selectedCols A (paperlibPivotPrefix hkn π))
    (pivotPrefixToSorted hkn π)]
  rw [selectedCols_submatrix_pivotPrefixToSorted]
  have hQR' : Aᵀᵀ.IsColPivotedQR π Q R := by simpa only [transpose_transpose] using hQR
  have hselect : (Aᵀ.rowSubmatrix (Matrix.pivotedRowEmbed hkn π)) =
      (A.submatrix id (Matrix.pivotedRowEmbed hkn π))ᵀ := rfl
  have hvolume := (hQR'.det_gram_colSelect_mul_eq_prod_sq hkn).2
  rw [transpose_colSelectMatrix_mul, hselect] at hvolume
  simpa only [det_mul, det_transpose, submatrix_apply, id_eq] using hvolume

/-- The local residual product agrees with the PaperLib diagonal product
along the same selected basis. -/
theorem cpqr_residual_prod_eq_paperlib_diag_prod {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) ℝ} (hA : OrthogonalRows A) {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin n) ℝ}
    (hQR : A.IsColPivotedQR π Q R)
    (hprefix : paperlibPivotPrefix (orthogonalRows_le A hA) π = cpqrSet A) :
    (∏ i : Fin k, residualSq A (cpqrIterate A i) (cpqrChosen A hA i i.isLt)) =
      ∏ i : Fin k, (R i (Fin.castLE (orthogonalRows_le A hA) i)) ^ 2 := by
  rw [← volumeWeight_cpqr_eq_residual_prod A hA, ← hprefix]
  exact paperlibPivotPrefix_volume_eq_prod_sq hQR (orthogonalRows_le A hA)

/-- Local CPQR chooses the least index among the positive maximizers. -/
theorem cpqrPivot_le_of_tie {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    {J : Finset (Fin n)} {j l : Fin n} (hj : cpqrPivot A J = some j)
    (hl : l ∉ J) (htie : residualSq A J l = residualSq A J j) : j ≤ l := by
  have hs := cpqrPivot_spec hj
  have hmem : l ∈ (unused J).filter (fun i =>
      residualSq A J i = maxResidual A J ∧ 0 < residualSq A J i) :=
    mem_filter.mpr ⟨by simp [unused, hl], htie.trans hs.2.1, htie ▸ hs.2.2⟩
  simp only [cpqrPivot] at hj
  split_ifs at hj with h
  injection hj with hmin
  rw [← hmin]
  exact min'_le _ l hmem

/-- On an orthogonal one-row frame an allowed PaperLib pivot can differ
from the deterministic local pivot at an exact tie. -/
theorem exists_paperlibPivotPrefix_ne_cpqrSet_of_tie :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (hA : OrthogonalRows A)
      (π : Equiv.Perm (Fin 2)) (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (R : Matrix (Fin 1) (Fin 2) ℝ),
      A.IsColPivotedQR π Q R ∧
      residualSq A ∅ 0 = residualSq A ∅ 1 ∧
      paperlibPivotPrefix (orthogonalRows_le A hA) π ≠ cpqrSet A := by
  let c : ℝ := Real.sqrt (1 / 2)
  let A : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => c
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hsquare : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hA : OrthogonalRows A := by
    change A * Aᵀ = 1
    ext i j
    fin_cases i
    fin_cases j
    change (∑ _ : Fin 2, c * c) = 1
    rw [Fin.sum_univ_two, ← pow_two, hsquare]
    norm_num
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hQR : A.IsColPivotedQR π 1 A := by
    refine ⟨(unitaryGroup (Fin 1) ℝ).one_mem, ?_, fun _ _ _ => hc.le, ?_, ?_⟩
    · rw [isUpperTrapezoidal_iff]
      intro i j h
      have hi : (i : ℕ) = 0 := Fin.val_eq_zero i
      omega
    · simpa only [Matrix.one_mul] using (show A.submatrix id π = A from rfl)
    · intro i j l _ _
      simp [A]
  have hr (j : Fin 2) : residualSq A ∅ j = c ^ 2 := by
    rw [residualSq_empty]
    exact Fin.sum_univ_one (fun _ : Fin 1 => c ^ 2)
  obtain ⟨j, hj⟩ := cpqrPivot_exists_of_pos A
    (show ∃ i : Fin 2, i ∈ unused ∅ ∧ 0 < residualSq A ∅ i from
      ⟨0, by simp [unused], by rw [hr, hsquare]; norm_num⟩)
  have hj0 : j = 0 := by
    have hjle := cpqrPivot_le_of_tie hj (notMem_empty (0 : Fin 2)) ((hr 0).trans (hr j).symm)
    exact le_antisymm hjle (Fin.zero_le _)
  subst j
  refine ⟨A, hA, π, 1, A, hQR, (hr 0).trans (hr 1).symm, ?_⟩
  have hpref : paperlibPivotPrefix (orthogonalRows_le A hA) π = {1} := by
    ext j
    simp [paperlibPivotPrefix, π]
  rw [hpref]
  simp [cpqrSet, cpqrIterate, hj]

end StructuredColumnSelection
