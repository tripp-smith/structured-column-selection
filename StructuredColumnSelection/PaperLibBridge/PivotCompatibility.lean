import StructuredColumnSelection.RowOrthoConstraints
import Mathlib.Logic.Equiv.Fintype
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

/-- Extend the finite ordered sequence of local CPQR pivots to a permutation. -/
private theorem exists_perm_following_cpqr {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin k,
      π (Fin.castLE (orthogonalRows_le A hA) i) = cpqrChosen A hA i i.isLt := by
  let e := Fin.castLEEmb (orthogonalRows_le A hA)
  exact Equiv.Perm.exists_extending_pair e
    (fun i : Fin k => cpqrChosen A hA i i.isLt)
    e.injective (fun _ _ h => cpqrChosen_injective A hA h)

/-- A column belongs to a pivot prefix exactly when its position precedes
the end of the prefix. -/
private theorem mem_paperlibPivotPrefix_iff_index_lt {t n : ℕ} (htn : t ≤ n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ paperlibPivotPrefix htn π ↔ (π.symm j).val < t := by
  simp only [paperlibPivotPrefix, mem_image, mem_univ, true_and, Matrix.pivotedRowEmbed_apply]
  constructor
  · rintro ⟨i, rfl⟩
    simpa only [Equiv.symm_apply_apply, Fin.val_castLE] using i.isLt
  · intro hj
    refine ⟨⟨(π.symm j).val, hj⟩, ?_⟩
    change π (π.symm j) = j
    exact π.apply_symm_apply j

/-- A permutation agreeing with the ordered local pivots reproduces their
selected set at every prefix. -/
private theorem paperlibPivotPrefix_eq_cpqrIterate {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (π : Equiv.Perm (Fin n))
    (horder : ∀ i : Fin k,
      π (Fin.castLE (orthogonalRows_le A hA) i) = cpqrChosen A hA i i.isLt)
    (t : ℕ) (ht : t ≤ k) :
    paperlibPivotPrefix (ht.trans (orthogonalRows_le A hA)) π = cpqrIterate A t := by
  induction t with
  | zero => simp [paperlibPivotPrefix, cpqrIterate]
  | succ t ih =>
    have htk : t < k := ht
    rw [(cpqrChosen_spec A hA htk).2.1, ← ih (Nat.le_of_lt htk)]
    ext j
    rw [mem_paperlibPivotPrefix_iff_index_lt, mem_insert,
      mem_paperlibPivotPrefix_iff_index_lt]
    have hj : j = cpqrChosen A hA t htk ↔ (π.symm j).val = t := by
      rw [← horder ⟨t, htk⟩, ← Equiv.symm_apply_eq]
      constructor
      · intro h
        simpa only [Fin.val_castLE] using congrArg Fin.val h
      · intro h
        apply Fin.ext
        simpa only [Fin.val_castLE] using h
    rw [hj]
    omega

/-- After the first `t` pivots, each column's squared residual is its energy
in the remaining Gram–Schmidt coordinates. -/
private theorem residualSq_cpqr_eq_gsR_tail {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (t : ℕ) (ht : t ≤ k) (j : Fin n) :
    residualSq A (cpqrIterate A t) j =
      ∑ s ∈ (univ : Finset (Fin k)).filter (fun s : Fin k => t ≤ (s : ℕ)),
        (gsR A hA s j) ^ 2 := by
  induction ht using Nat.decreasingInduction with
  | self =>
    have hsum := residualEnergy A hA (cpqrIterate A k) (gramIterate_det_ne_zero A hA k le_rfl)
    rw [(cpqrIterate_invariant A hA k le_rfl).1, sub_self] at hsum
    have hzero := (sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (univ : Finset (Fin n))) => residualSq_nonneg A (cpqrIterate A k) i)).mp hsum
    have hempty : (univ : Finset (Fin k)).filter (fun s : Fin k => k ≤ (s : ℕ)) = ∅ := by
      ext s
      simp [not_le.mpr s.isLt]
    simpa [hempty] using hzero j (mem_univ j)
  | of_succ t ht ih =>
    let p : Fin k := ⟨t, ht⟩
    have hsets : (univ : Finset (Fin k)).filter (fun s : Fin k => t ≤ (s : ℕ)) =
        insert p (univ.filter (fun s : Fin k => t + 1 ≤ (s : ℕ))) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hs
        by_cases he : s.val = t
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | hs)
        · exact le_rfl
        · omega
    have hnot : p ∉ univ.filter (fun s : Fin k => t + 1 ≤ (s : ℕ)) := by simp [p]
    have hsquare : (gsR A hA p j)^2 =
        (A.col j ⬝ᵥ gsW A hA t)^2 * (gsδ A hA t)⁻¹ := by
      rw [gsR_apply, mul_pow, inv_pow, gsδ_sqrt_sq]
    rw [hsets, sum_insert hnot, ← ih, hsquare]
    linarith [residualSq_downdate A hA ht j]

/-- Columns are the normalized residual directions of the local pivots. -/
private noncomputable def cpqrOrthoFactor {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) : Matrix (Fin k) (Fin k) ℝ :=
  fun i s => gsW A hA s i * (Real.sqrt (gsδ A hA s))⁻¹

private theorem cpqrOrthoFactor_transpose_mul_self {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    (cpqrOrthoFactor A hA)ᵀ * cpqrOrthoFactor A hA = 1 := by
  let d (s : Fin k) := (Real.sqrt (gsδ A hA s))⁻¹
  apply Matrix.ext
  intro s t
  have hentry : ((cpqrOrthoFactor A hA)ᵀ * cpqrOrthoFactor A hA) s t =
      d s * d t * (gsW A hA s ⬝ᵥ gsW A hA t) := by
    rw [Matrix.mul_apply, dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change gsW A hA s i * d s * (gsW A hA t i * d t) = _
    ring
  rw [hentry]
  by_cases hst : s = t
  · subst t
    rw [gsW_sq A hA s.isLt, Matrix.one_apply_eq]
    dsimp [d]
    rw [mul_assoc, mul_comm (Real.sqrt (gsδ A hA s))⁻¹ (gsδ A hA s),
      gsδ_mul_inv_sqrt, inv_mul_cancel₀ (gsδ_sqrt_ne_zero A hA s)]
  · rw [gsW_orth' A hA hst, mul_zero, Matrix.one_apply_ne hst]

private theorem cpqrOrthoFactor_coordinates {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    (cpqrOrthoFactor A hA)ᵀ * A = gsR A hA := by
  apply Matrix.ext
  intro s j
  rw [Matrix.mul_apply, gsR_apply, dotProduct, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change gsW A hA s i * (Real.sqrt (gsδ A hA s))⁻¹ * A i j =
    A i j * gsW A hA s i * (Real.sqrt (gsδ A hA s))⁻¹
  ring

private theorem isColPivotedQR_of_cpqr_order {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (π : Equiv.Perm (Fin n))
    (horder : ∀ i : Fin k,
      π (Fin.castLE (orthogonalRows_le A hA) i) = cpqrChosen A hA i i.isLt) :
    A.IsColPivotedQR π (cpqrOrthoFactor A hA) ((gsR A hA).submatrix id π) := by
  let hkn := orthogonalRows_le A hA
  let Q := cpqrOrthoFactor A hA
  let R := (gsR A hA).submatrix id π
  have hQTQ : Qᵀ * Q = 1 := cpqrOrthoFactor_transpose_mul_self A hA
  have hU : Q ∈ unitaryGroup (Fin k) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hQTQ
  have hQQT : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hU
  have hDiag (i : Fin k) : R i (Fin.castLE hkn i) = Real.sqrt (gsδ A hA i) := by
    change gsR A hA i (π (Fin.castLE hkn i)) = _
    rw [horder, gsR_pivot, gsU_apply_diag, one_mul]
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · apply isUpperTrapezoidal_iff.mpr
    intro i j hji
    let t : Fin k := ⟨j, hji.trans i.isLt⟩
    have hidx : Fin.castLE hkn t = j := Fin.ext rfl
    change gsR A hA i (π j) = _
    rw [← hidx, horder, gsR_pivot, gsU_apply_of_gt A hA hji, zero_mul]
  · intro i j hij
    have hj : Fin.castLE hkn i = j := Fin.ext hij
    change 0 ≤ R i j
    rw [← hj, hDiag]
    exact Real.sqrt_nonneg _
  · have hQA : Q * gsR A hA = A := by
      rw [← cpqrOrthoFactor_coordinates A hA]
      change Q * (Qᵀ * A) = A
      rw [← Matrix.mul_assoc, hQQT, Matrix.one_mul]
    apply Matrix.ext
    intro i j
    change A i (π j) = (Q * R) i j
    rw [← hQA]
    rfl
  · intro i j l hij hjl
    have hj : Fin.castLE hkn i = j := Fin.ext hij
    have hnot : π l ∉ cpqrIterate A i := by
      rw [← paperlibPivotPrefix_eq_cpqrIterate A hA π horder i (Nat.le_of_lt i.isLt),
        mem_paperlibPivotPrefix_iff_index_lt, Equiv.symm_apply_apply]
      omega
    have hu : π l ∈ unused (cpqrIterate A i) := by simp [unused, hnot]
    have hm := residualSq_le_maxResidual A ⟨π l, hu⟩ hu
    rw [← (cpqrChosen_spec A hA i.isLt).2.2.1, ← gsδ_eq A hA i.isLt] at hm
    change (∑ s ∈ univ.filter (fun s : Fin k => (i : ℕ) ≤ (s : ℕ)), ‖R s l‖ ^ 2) ≤
      ‖R i j‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← hj, hDiag, gsδ_sqrt_sq]
    exact (residualSq_cpqr_eq_gsR_tail A hA i (Nat.le_of_lt i.isLt) (π l)).symm.le.trans hm

/-- There is a PaperLib QR whose ordered pivots agree with the local least-index
CPQR, with the same prefix sets and squared pivot residuals. -/
theorem exists_paperlibQR_following_cpqr {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ)
      (R : Matrix (Fin k) (Fin n) ℝ),
      A.IsColPivotedQR π Q R ∧
      (∀ i : Fin k, π (Fin.castLE (orthogonalRows_le A hA) i) = cpqrChosen A hA i i.isLt) ∧
      (∀ (t : ℕ) (ht : t ≤ k),
        paperlibPivotPrefix (ht.trans (orthogonalRows_le A hA)) π = cpqrIterate A t) ∧
      (∀ i : Fin k, (R i (Fin.castLE (orthogonalRows_le A hA) i)) ^ 2 =
        residualSq A (cpqrIterate A i) (cpqrChosen A hA i i.isLt)) := by
  obtain ⟨π, horder⟩ := exists_perm_following_cpqr A hA
  refine ⟨π, cpqrOrthoFactor A hA, (gsR A hA).submatrix id π,
    isColPivotedQR_of_cpqr_order A hA π horder, horder,
    paperlibPivotPrefix_eq_cpqrIterate A hA π horder, ?_⟩
  intro i
  change (gsR A hA i (π (Fin.castLE (orthogonalRows_le A hA) i))) ^ 2 = _
  rw [horder, gsR_pivot, gsU_apply_diag, one_mul, gsδ_sqrt_sq, gsδ_eq A hA i.isLt]

end StructuredColumnSelection
