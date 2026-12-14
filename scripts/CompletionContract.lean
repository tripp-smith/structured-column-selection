import StructuredColumnSelection.Theorems

/-! Public-only expected-type consumers. Extra support/coefficient assumptions
cannot be added silently to the all-frame inequality/probability contracts.
The original unconditional equality is intentionally not asserted: it is false. -/
open StructuredColumnSelection Classical Finset
open scoped Matrix

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      volumeWeight A J * ((selectedColGram A J)⁻¹).trace ≤
      (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) :=
  milestoneD_actual_expected_inv_trace_le A hA

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ∑ J ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun J => (selectedColGram A J).det ≠ 0 ∧
        ∀ x : Fin J.card → ℝ, vecEnergy x ≤
          (((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ) *
            vecEnergy (selectedCols A J *ᵥ x)), volumeWeight A J :=
  by
    classical
    have hset :
        ((univ : Finset (Fin n)).powersetCard k).filter
          (actualInverseEnergyGood A (((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ)) =
        ((univ : Finset (Fin n)).powersetCard k).filter
          (fun J => (selectedColGram A J).det ≠ 0 ∧
            ∀ x : Fin J.card → ℝ, vecEnergy x ≤
              (((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ) *
                vecEnergy (selectedCols A J *ᵥ x)) := by
      ext J
      simp only [mem_filter, actualInverseEnergyGood]
    simpa only [hset] using (milestoneD_actual_inverse_energy_good_mass A hA hδ)

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    ∑ J ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun J => (selectedColGram A J).det = 0), volumeWeight A J = 0 :=
  milestoneD_singular_volume_mass_zero A

example : ∃ A : Matrix (Fin 1) (Fin 2) ℝ, OrthogonalRows A ∧
    (∑ J ∈ (univ : Finset (Fin 2)).powersetCard 1,
      volumeWeight A J * ((selectedColGram A J)⁻¹).trace) ≠ (2 : ℝ) :=
  milestoneD_actual_expectation_equality_obstruction

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hfull : ∀ J : Finset (Fin n), J.card = k → (selectedColGram A J).det ≠ 0) :
    ∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      volumeWeight A J * ((selectedColGram A J)⁻¹).trace =
      (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) :=
  milestoneD_actual_expected_inv_trace_eq_of_full_support A hA hfull


-- All-frame reverse recursion law; no full-support, coefficient or endpoint-card assumption.
example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (J : Finset (Fin n)) :
    reverseEndpointMass A (n-k) univ J = volumeWeight A J :=
  milestoneD_reverse_sampler_law A hA J

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n))
    (hs : k < S.card) (hV : 0 < retainedVolume A S) :
    (∀ i ∈ S, 0 ≤ reverseDeleteProb A S i) ∧
      ∑ i ∈ S, reverseDeleteProb A S i = 1 :=
  milestoneB_reverse_transition_normalization A S hs hV

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ∑ J ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (actualInverseEnergyGood A (((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ)),
      reverseEndpointMass A (n-k) univ J :=
  milestoneD_reverse_inverse_energy_good_mass A hA hδ

-- Bounded core only: these consumers do not assert an adverse-family endpoint.
example {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : (∑ i : Fin k, ∑ j : Fin k, R i j ^ 2) ≤ 1) (t : ℕ) (ht : 0 < t) :
    ∃ A : Matrix (Fin k) (Fin (k+k*t)) ℝ, A * Aᵀ = 1 ∧
      (∀ i j : Fin k, A i (j.castAdd (k*t)) = R i j) ∧
      ∀ j : Fin (k*t), (∑ i : Fin k, A i (j.natAdd k)^2) ≤ (k : ℝ) / t :=
  milestoneE_wide_completion_orthogonal R hR t ht

example {k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin k) (Fin n) ℝ)
    (hupper : ∀ i j : Fin k, (j : ℕ) < (i : ℕ) → A i (Fin.castLE hkn j) = 0)
    (hdiag : ∀ i : Fin k, A i (Fin.castLE hkn i) ≠ 0) :
    ∀ t ≤ k, (selectedColGram A (widePrefix n t)).det ≠ 0 ∧
      ∀ x, selectedProjector A (widePrefix n t) *ᵥ x =
        (fun i : Fin k => if (i : ℕ) < t then x i else 0) :=
  milestoneE_triangular_prefix_projector hkn A hupper hdiag

example {k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin k) (Fin n) ℝ)
    (hupper : ∀ i j : Fin k, (j : ℕ) < (i : ℕ) → A i (Fin.castLE hkn j) = 0)
    (hdiag : ∀ i : Fin k, A i (Fin.castLE hkn i) ≠ 0)
    (t : ℕ) (ht : t ≤ k) (j : Fin n) :
    residualSq A (widePrefix n t) j =
      ∑ i : Fin k, if t ≤ (i : ℕ) then A i j ^ 2 else 0 :=
  milestoneE_triangular_prefix_residual hkn A hupper hdiag t ht j

example {k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin k) (Fin n) ℝ)
    (hupper : ∀ i j : Fin k, (j : ℕ) < (i : ℕ) → A i (Fin.castLE hkn j) = 0)
    (hdiag : ∀ i : Fin k, A i (Fin.castLE hkn i) ≠ 0)
    (htail : ∀ p : Fin k, ∀ j : Fin n, (p : ℕ) < (j : ℕ) →
      (∑ i : Fin k, if (p : ℕ) ≤ (i : ℕ) then A i j ^ 2 else 0) <
        A p (Fin.castLE hkn p)^2) :
    ∀ t ≤ k, cpqrIterate A t = widePrefix n t :=
  milestoneE_triangular_prefix_pivots hkn A hupper hdiag htail

example {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i < m*m) :
    (1 / (2 * ((m*m : ℕ) : ℝ))) / 2 <
      (1 / (2 * ((m*m : ℕ) : ℝ))) *
        ((4*(m : ℝ)^2-1)/(4*(m : ℝ)^2+1))^i :=
  milestoneE_wide_parameter_diagonal_lower hm hi

/-!
Outcome 2 is the adverse family below. These consumers do not assert a
polynomial inverse bound for every orthogonal-row matrix, a static class,
or the CSSP comparison. `frame38` stays in `SmallInstanceChecks.lean`.
-/

example {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : Matrix (Fin (wideDim m)) (Fin (wideWidth m)) ℝ,
      ∃ x : Fin (widePrefix (wideWidth m) (wideDim m)).card → ℝ,
        A * Aᵀ = 1 ∧
        (∀ i j : Fin (wideDim m),
          A i (j.castAdd (wideDim m * wideRepeats m)) = wideTriangular m i j) ∧
        cpqrSet A = widePrefix (wideWidth m) (wideDim m) ∧
        (∑ i, (selectedCols A (widePrefix (wideWidth m) (wideDim m)) *ᵥ x) i ^ 2) = 1 ∧
        ((2 * (m : ℝ) / 3) * ((4 : ℝ) / 3) ^ (m - 1)) ^ 2 ≤ ∑ i, x i ^ 2 :=
  milestoneE_wide_adverse_family hm

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k n : ℕ, ∃ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ x : Fin (cpqrSet A).card → ℝ,
        A * Aᵀ = 1 ∧
        C * ((n + k + 1 : ℕ) : ℝ) ^ (2 * d) *
          (∑ i, (selectedCols A (cpqrSet A) *ᵥ x) i ^ 2) < ∑ i, x i ^ 2 :=
  milestoneE_cpqr_no_joint_polynomial d hC

example {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k n : ℕ, ∃ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ x : Fin (cpqrSet A).card → ℝ,
        OrthogonalRows A ∧
        ColumnIncoherent A ρ ∧
        C * ((n + k + 1 : ℕ) : ℝ) ^ (2 * d) *
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) < vecEnergy x :=
  milestoneE_incoherent_no_joint_polynomial hρ d hC

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k n : ℕ, ∃ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ x : Fin (cpqrSet A).card → ℝ,
        OrthogonalRows A ∧
        (∃ j1 j2 : Fin n, j1 ≠ j2 ∧ (∀ i, A i j1 = A i j2) ∧
          0 < residualSq A ∅ j1 ∧
          |colInner A j1 j2| /
            (Real.sqrt (residualSq A ∅ j1) * Real.sqrt (residualSq A ∅ j2)) = 1) ∧
        C * ((n + k + 1 : ℕ) : ℝ) ^ (2 * d) *
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) < vecEnergy x :=
  milestoneE_normalized_coherence_one d hC

example {m : ℕ} (hm : 2 ≤ m) {N : ℕ}
    (C : Matrix (Fin (wideDim m)) (Fin (wideDim m)) ℝ)
    (hCC : wideTriangular m * (wideTriangular m)ᵀ + C * Cᵀ = 1)
    (W : Matrix (Fin (wideDim m)) (Fin N) ℝ) (hW : W * Wᵀ = 1)
    (hcol : ∀ j : Fin N, (∑ q, W q j ^ 2) ≤ 1 / (wideRepeats m : ℝ)) :
    ∃ A : Matrix (Fin (wideDim m)) (Fin (wideDim m + N)) ℝ,
      ∃ x : Fin (widePrefix (wideDim m + N) (wideDim m)).card → ℝ,
        A * Aᵀ = 1 ∧
        (∀ i j : Fin (wideDim m), A i (j.castAdd N) = wideTriangular m i j) ∧
        (∀ (i : Fin (wideDim m)) (j : Fin N),
          A i (j.natAdd (wideDim m)) = (C * W) i j) ∧
        cpqrSet A = widePrefix (wideDim m + N) (wideDim m) ∧
        (∑ i, (selectedCols A (widePrefix (wideDim m + N) (wideDim m)) *ᵥ x) i ^ 2) = 1 ∧
        ((2 * (m : ℝ) / 3) * ((4 : ℝ) / 3) ^ (m - 1)) ^ 2 ≤ ∑ i, x i ^ 2 :=
  milestoneE_design_adverse_family hm C hCC W hW hcol

example {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : (∑ i, ∑ j, R i j ^ 2) ≤ 1) :
    ∃ C : Matrix (Fin k) (Fin k) ℝ,
      Cᵀ = C ∧ R * Rᵀ + C * Cᵀ = 1 ∧
      (∀ w v : Fin k → ℝ,
        (C *ᵥ w) ⬝ᵥ (C *ᵥ v) = w ⬝ᵥ v - (Rᵀ *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ v)) ∧
      (∀ w : Fin k → ℝ,
        (1 - ∑ i, ∑ j, R i j ^ 2) * (∑ i, w i ^ 2) ≤ ∑ i, (C *ᵥ w) i ^ 2 ∧
          (∑ i, (C *ᵥ w) i ^ 2) ≤ ∑ i, w i ^ 2) ∧
      ∀ v : Fin k → ℝ,
        (∑ i, ((C - 1) *ᵥ v) i ^ 2) ≤ (∑ i, ∑ j, R i j ^ 2) ^ 2 * ∑ i, v i ^ 2 :=
  milestoneE_symmetric_completion R hR

example (n : ℕ) :
    ∃ W : Matrix (Fin (n + 3)) (Fin (4 * ((n + 3) * (n + 2) * (n + 1)))) ℝ,
      W * Wᵀ = 1 ∧
      (∀ j, (∑ i, W i j ^ 2) = 1 / (4 * (((n : ℝ) + 2) * ((n : ℝ) + 1)))) ∧
      ∀ a b, a ≠ b →
        |∑ i, W i a * W i b| ≤
          13 / 14 * (Real.sqrt (∑ i, W i a ^ 2) * Real.sqrt (∑ i, W i b ^ 2)) :=
  milestoneE_triple_design n

example {m : ℕ} (hm : 3 ≤ m) :
    ∃ A : Matrix (Fin (wideDim m)) (Fin (wideDim m + 4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))) ℝ,
    ∃ C : Matrix (Fin (wideDim m)) (Fin (wideDim m)) ℝ,
    ∃ W : Matrix (Fin (wideDim m)) (Fin (4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))) ℝ,
    ∃ x : Fin (widePrefix (wideDim m + 4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))
      (wideDim m)).card → ℝ,
      A * Aᵀ = 1 ∧
      (∀ i j : Fin (wideDim m), A i (j.castAdd _) = ((3 : ℝ) • wideTriangular m) i j) ∧
      (∀ (i : Fin (wideDim m)) (j : Fin (4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))),
        A i (j.natAdd (wideDim m)) = (C * W) i j) ∧
      Cᵀ = C ∧ ((3 : ℝ) • wideTriangular m) * ((3 : ℝ) • wideTriangular m)ᵀ + C * Cᵀ = 1 ∧
      (∑ i, ∑ j, ((3 : ℝ) • wideTriangular m) i j ^ 2) ≤ 45 / (16 * ((wideDim m : ℕ) : ℝ)) ∧
      (∀ w v : Fin (wideDim m) → ℝ,
        (C *ᵥ w) ⬝ᵥ (C *ᵥ v) = w ⬝ᵥ v -
          (((3 : ℝ) • wideTriangular m)ᵀ *ᵥ w) ⬝ᵥ (((3 : ℝ) • wideTriangular m)ᵀ *ᵥ v)) ∧
      (∀ w : Fin (wideDim m) → ℝ,
        (1 - ∑ i, ∑ j, ((3 : ℝ) • wideTriangular m) i j ^ 2) * (∑ i, w i ^ 2) ≤
            ∑ i, (C *ᵥ w) i ^ 2 ∧
          (∑ i, (C *ᵥ w) i ^ 2) ≤ ∑ i, w i ^ 2) ∧
      (∀ v : Fin (wideDim m) → ℝ,
        (∑ i, ((C - 1) *ᵥ v) i ^ 2) ≤
          (∑ i, ∑ j, ((3 : ℝ) • wideTriangular m) i j ^ 2) ^ 2 * ∑ i, v i ^ 2) ∧
      W * Wᵀ = 1 ∧
      (∀ j, (∑ i, W i j ^ 2) =
        1 / (4 * ((((wideDim m : ℕ) : ℝ) - 1) * (((wideDim m : ℕ) : ℝ) - 2)))) ∧
      (∀ a b, a ≠ b → |∑ i, W i a * W i b| ≤
        13 / 14 * (Real.sqrt (∑ i, W i a ^ 2) * Real.sqrt (∑ i, W i b ^ 2))) ∧
      cpqrSet A = widePrefix (wideDim m + 4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))
        (wideDim m) ∧
      (∑ i, (selectedCols A
        (widePrefix (wideDim m + 4 * ((wideDim m - 3 + 3) * (wideDim m - 3 + 2) * (wideDim m - 3 + 1)))
          (wideDim m)) *ᵥ x) i ^ 2) = 1 ∧
      ((2 * (m : ℝ) / 3) * ((4 : ℝ) / 3) ^ (m - 1)) ^ 2 / 9 ≤ ∑ i, x i ^ 2 :=
  milestoneE_scaled_triple_frame hm

example {m : ℕ} (hm : 3 ≤ m) :
    ∃ A : Matrix (Fin (wideDim m)) (Fin (wideDim m + tripleCount (wideDim m - 3))) ℝ,
    ∃ C : Matrix (Fin (wideDim m)) (Fin (wideDim m)) ℝ,
    ∃ W : Matrix (Fin (wideDim m)) (Fin (tripleCount (wideDim m - 3))) ℝ,
    ∃ x : Fin (widePrefix (wideDim m + tripleCount (wideDim m - 3)) (wideDim m)).card → ℝ,
      A * Aᵀ = 1 ∧
      (∀ i j : Fin (wideDim m), A i (j.castAdd _) = scaledBlock m i j) ∧
      (∀ (i : Fin (wideDim m)) (j : Fin (tripleCount (wideDim m - 3))),
        A i (j.natAdd (wideDim m)) = (C * W) i j) ∧
      Cᵀ = C ∧ scaledBlock m * (scaledBlock m)ᵀ + C * Cᵀ = 1 ∧
      (∑ i, ∑ j, scaledBlock m i j ^ 2) ≤ 45 / (16 * (wideDim m : ℝ)) ∧
      (∀ w v : Fin (wideDim m) → ℝ,
        (C *ᵥ w) ⬝ᵥ (C *ᵥ v) = w ⬝ᵥ v -
          ((scaledBlock m)ᵀ *ᵥ w) ⬝ᵥ ((scaledBlock m)ᵀ *ᵥ v)) ∧
      (∀ w : Fin (wideDim m) → ℝ,
        (1 - ∑ i, ∑ j, scaledBlock m i j ^ 2) * (∑ i, w i ^ 2) ≤
            ∑ i, (C *ᵥ w) i ^ 2 ∧
          (∑ i, (C *ᵥ w) i ^ 2) ≤ ∑ i, w i ^ 2) ∧
      (∀ v : Fin (wideDim m) → ℝ,
        (∑ i, ((C - 1) *ᵥ v) i ^ 2) ≤
          (∑ i, ∑ j, scaledBlock m i j ^ 2) ^ 2 * ∑ i, v i ^ 2) ∧
      W * Wᵀ = 1 ∧
      (∀ j, (∑ i, W i j ^ 2) =
        1 / (4 * (((wideDim m : ℝ) - 1) * ((wideDim m : ℝ) - 2)))) ∧
      (∀ a b, a ≠ b → |∑ i, W i a * W i b| ≤
        13 / 14 * (Real.sqrt (∑ i, W i a ^ 2) * Real.sqrt (∑ i, W i b ^ 2))) ∧
      cpqrSet A = widePrefix (wideDim m + tripleCount (wideDim m - 3)) (wideDim m) ∧
      (∑ i, (selectedCols A
        (widePrefix (wideDim m + tripleCount (wideDim m - 3)) (wideDim m)) *ᵥ x) i ^ 2) = 1 ∧
      ((2 * (m : ℝ) / 3) * ((4 : ℝ) / 3) ^ (m - 1)) ^ 2 / 9 ≤ ∑ i, x i ^ 2 ∧
      (∀ a b : Fin (tripleCount (wideDim m - 3)), a ≠ b →
        |∑ i, A i (a.natAdd (wideDim m)) * A i (b.natAdd (wideDim m))| ≤
          (13 / 14 + 45 / (16 * (wideDim m : ℝ))) / (1 - 45 / (16 * (wideDim m : ℝ))) *
            (Real.sqrt (∑ i, A i (a.natAdd (wideDim m)) ^ 2) *
              Real.sqrt (∑ i, A i (b.natAdd (wideDim m)) ^ 2))) ∧
      ∀ (j : Fin (wideDim m)) (a : Fin (tripleCount (wideDim m - 3))),
        |∑ i, A i (j.castAdd _) * A i (a.natAdd (wideDim m))| ≤
          (3 * (1 + 1 / (m : ℝ)) / Real.sqrt 14 + 45 / (16 * (wideDim m : ℝ))) /
              Real.sqrt (1 - 45 / (16 * (wideDim m : ℝ))) *
            (Real.sqrt (∑ i, A i (j.castAdd _) ^ 2) *
              Real.sqrt (∑ i, A i (a.natAdd (wideDim m)) ^ 2)) :=
  milestoneE_scaled_triple_frame_filler_coherence hm

example {m : ℕ} (hm : 2 ≤ m) {i j : Fin (wideDim m)} (hij : i ≠ j) :
    |∑ row, scaledBlock m row i * scaledBlock m row j| ≤
      (1 / 2 + 1 / (m : ℝ)) *
        (Real.sqrt (vecEnergy (fun row => scaledBlock m row i)) *
          Real.sqrt (vecEnergy (fun row => scaledBlock m row j))) :=
  milestoneE_scaled_block_leading_coherence hm hij

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k n : ℕ, ∃ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ x : Fin (cpqrSet A).card → ℝ,
        OrthogonalRows A ∧
        (∀ j, 0 < residualSq A ∅ j) ∧
        (∀ j1 j2, j1 ≠ j2 →
          |colInner A j1 j2| ≤ (19 / 20) *
            (Real.sqrt (residualSq A ∅ j1) * Real.sqrt (residualSq A ∅ j2))) ∧
        C * ((n + k + 1 : ℕ) : ℝ) ^ (2 * d) *
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) < vecEnergy x :=
  milestoneE_bounded_coherence_no_polynomial d hC

example :
    ∃ k n : ℕ, ∃ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ x : Fin (cpqrSet A).card → ℝ,
        A * Aᵀ = 1 ∧
        (max ((n : ℝ) ^ 3) (max ((k : ℝ) ^ 3)
          (((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ^ 2))) ^ 2 *
          (∑ i, (selectedCols A (cpqrSet A) *ᵥ x) i ^ 2) < ∑ i, x i ^ 2 :=
  milestoneE_cpqr_named_polynomial_obstruction

example {m n k : ℕ}
    (A E : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Qᵀ * Q = 1)
    (J : Finset (Fin n)) (hJ : J.card = k)
    (hInv : IsUnit (Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id).det)
    (hA : A = U * S * Qᵀ + E) :
    spectralNorm (A - (A * colEmbed (J.orderEmbOfFin hJ).toEmbedding) *
        (((Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id)ᵀ)⁻¹ * Qᵀ)) ≤
      (1 + spectralNorm (Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id)⁻¹) *
        spectralNorm E :=
  milestoneF_cssp_spectral A E U S Q hQ J hJ hInv hA

example {m n k : ℕ}
    (A E : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Qᵀ * Q = 1)
    (J : Finset (Fin n)) (hJ : J.card = k)
    (hInv : IsUnit (Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id).det)
    (hA : A = U * S * Qᵀ + E) :
    frobeniusNorm (A - (A * colEmbed (J.orderEmbOfFin hJ).toEmbedding) *
        (((Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id)ᵀ)⁻¹ * Qᵀ)) ≤
      (1 + spectralNorm (Q.submatrix (J.orderEmbOfFin hJ).toEmbedding id)⁻¹) *
        frobeniusNorm E :=
  milestoneF_cssp_frobenius A E U S Q hQ J hJ hInv hA

example {k t : ℕ} (B : Matrix (Fin k) (Fin t) ℝ) (v : Fin k → ℝ)
    (hG : (Bᵀ * B).det ≠ 0)
    (hs : v ⬝ᵥ v - ((Bᵀ *ᵥ v) ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v))) ≠ 0) :
    (((appendColumn B v)ᵀ * appendColumn B v)⁻¹).trace =
      ((Bᵀ * B)⁻¹).trace +
        (1 + (((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)) ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)))) /
          (v ⬝ᵥ v - ((Bᵀ *ᵥ v) ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)))) :=
  milestoneE_append_inv_trace_increment B v hG hs

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (J : Finset (Fin n)) (hG : (selectedColGram A J).det ≠ 0)
    (ht : J.card < k) :
    ∃ j, j ∉ J ∧ 0 < residualSq A J j ∧
      (1 + (((selectedColGram A J)⁻¹ *ᵥ
          ((selectedCols A J)ᵀ *ᵥ fun i => A i j)) ⬝ᵥ
        ((selectedColGram A J)⁻¹ *ᵥ
          ((selectedCols A J)ᵀ *ᵥ fun i => A i j)))) / residualSq A J j ≤
        (((n : ℝ) - J.card) + ((selectedColGram A J)⁻¹).trace - J.card) /
          ((k : ℝ) - J.card) :=
  milestoneE_best_column_increment_le A hA J hG ht

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (J : Finset (Fin n)) (hG : (selectedColGram A J).det ≠ 0)
    (ht : J.card < k)
    (hf : ((selectedColGram A J)⁻¹).trace ≤
      (J.card : ℝ) * ((n : ℝ) - J.card + 1) / ((k : ℝ) - J.card + 1)) :
    ∃ j, j ∉ J ∧
      (((appendColumn (selectedCols A J) (fun i => A i j))ᵀ *
          appendColumn (selectedCols A J) (fun i => A i j))⁻¹).trace ≤
        ((J.card : ℝ) + 1) * ((n : ℝ) - J.card) / ((k : ℝ) - J.card) :=
  milestoneE_inv_trace_growth_step A hA J hG ht hf

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ J : Finset (Fin n), J.card = k ∧ (selectedColGram A J).det ≠ 0 ∧
      ((selectedColGram A J)⁻¹).trace ≤ (k : ℝ) * ((n : ℝ) - k + 1) :=
  milestoneE_minimizing_inv_trace_le A hA

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ J : Finset (Fin n), J.card = k ∧ (selectedColGram A J).det ≠ 0 ∧
      ∀ x : Fin J.card → ℝ,
        vecEnergy x ≤
          (1 + (k : ℝ) * ((n : ℝ) - k)) *
            vecEnergy (selectedCols A J *ᵥ x) :=
  milestoneE_minimizing_inv_spectral_le A hA

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    (incrementSet A).card = k ∧
      (selectedColGram A (incrementSet A)).det ≠ 0 ∧
      ((selectedColGram A (incrementSet A))⁻¹).trace ≤
        (k : ℝ) * ((n : ℝ) - k + 1) ∧
      ∀ x : Fin (incrementSet A).card → ℝ,
        vecEnergy x ≤
          (1 + (k : ℝ) * ((n : ℝ) - k)) *
            vecEnergy (selectedCols A (incrementSet A) *ᵥ x) :=
  milestoneE_increment_set_bound A hA

example :
    ∃ A : Matrix (Fin 2) (Fin 5) ℝ,
      OrthogonalRows A ∧ incrementSet A ≠ cpqrSet A :=
  milestoneE_increment_set_ne_cpqr

example :
    ∃ A : Matrix (Fin 2) (Fin 5) ℝ,
      OrthogonalRows A ∧
        (∀ j : Fin 5, (13 : ℝ) / 50 ≤ residualSq A ∅ j ∧
          residualSq A ∅ j ≤ (16 : ℝ) / 25) ∧
        residualSq A ∅ (0 : Fin 5) = (16 : ℝ) / 25 ∧
        residualSq A ∅ (2 : Fin 5) = (13 : ℝ) / 50 ∧
        ((16 : ℝ) / 25) / ((13 : ℝ) / 50) = 32 / 13 ∧
        incrementSet A ≠ cpqrSet A :=
  milestoneE_leverage_ratio_pivot_split

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hE : ∀ i j : Fin n, colInner A i i = colInner A j j)
    (hk : 0 < k) (hn : 0 < n) (J : Finset (Fin n))
    (horth : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → colInner A i j = 0) :
    cpqrPivot A J = incrementPivot A J :=
  milestoneE_equal_energy_orthogonal_block_same_pivot A hA hE hk hn J horth

example :
    OrthogonalRows blockFrame ∧
      (∀ i j : Fin 6, colInner blockFrame i i = colInner blockFrame j j) ∧
        colInner blockFrame 0 1 ≠ 0 ∧
          colInner blockFrame 0 5 = 0 ∧
            cpqrPivot blockFrame blockJ = some 5 ∧
              incrementPivot blockFrame blockJ = some 3 :=
  milestoneE_equal_energy_block_pivot_split

example :
    OrthogonalRows pathFrame ∧
      (∀ i j : Fin 6, colInner pathFrame i i = colInner pathFrame j j) ∧
        colInner pathFrame 0 2 ≠ 0 ∧
          cpqrPivot pathFrame ∅ = some 0 ∧
            incrementPivot pathFrame ∅ = some 0 ∧
              cpqrPivot pathFrame ({0} : Finset (Fin 6)) = some 2 ∧
                incrementPivot pathFrame ({0} : Finset (Fin 6)) = some 2 ∧
                  cpqrPivot pathFrame pathJ = some 3 ∧
                    incrementPivot pathFrame pathJ = some 5 ∧
                      cpqrSet pathFrame ≠ incrementSet pathFrame :=
  milestoneE_equal_energy_third_pivot_split

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (J : Finset (Fin n))
    (hG : (selectedColGram A J).det ≠ 0)
    (hzero : ∀ j ∈ incrementCandidates A J,
      (((selectedColGram A J)⁻¹ *ᵥ
          ((selectedCols A J)ᵀ *ᵥ fun i => A i j)) ⬝ᵥ
        ((selectedColGram A J)⁻¹ *ᵥ
          ((selectedCols A J)ᵀ *ᵥ fun i => A i j))) = 0) :
    incrementPivot A J = cpqrPivot A J :=
  milestoneE_zero_coeff_same_pivot A J hG hzero

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hC : ColumnIncoherent A 0) :
    (cpqrSet A).card = k ∧
      (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        (k : ℝ) * ((n : ℝ) - k + 1) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          (1 + (k : ℝ) * ((n : ℝ) - k)) *
            vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) :=
  milestoneE_incoherent_zero_cpqr_bound A hA hC

example {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : Matrix (Fin (wideDim m)) (Fin (wideWidth m)) ℝ,
      OrthogonalRows A ∧ ¬ ColumnIncoherent A 0 :=
  milestoneE_wide_not_incoherent_zero hm

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hE : ∀ i j : Fin n, colInner A i i = colInner A j j)
    (hk : 2 ≤ k) (hn : 0 < n) :
    cpqrPivot A ∅ = some ⟨0, hn⟩ ∧
    cpqrPivot A {⟨0, hn⟩} = incrementPivot A {⟨0, hn⟩} ∧
    (selectedColGram A (cpqrIterate A 2)).det ≠ 0 ∧
    ((selectedColGram A (cpqrIterate A 2))⁻¹).trace ≤
      (2 : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) - 1) :=
  milestoneE_equal_energy_cpqr_prefix_trace A hA hE hk hn

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hE : ∀ i j : Fin n, colInner A i i = colInner A j j)
    (hk : 2 ≤ k) (hn : 0 < n)
    (x : Fin (cpqrIterate A 2).card → ℝ) :
    ((k : ℝ) - 1) / (2 * ((n : ℝ) - 1)) * vecEnergy x ≤
      vecEnergy (selectedCols A (cpqrIterate A 2) *ᵥ x) :=
  milestoneE_equal_energy_cpqr_prefix_rayleigh A hA hE hk hn x

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hE : ∀ i j : Fin n, colInner A i i = colInner A j j)
    (hk : 3 ≤ k) (hn : 0 < n) :
    (selectedColGram A (cpqrIterate A 3)).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A 3))⁻¹).trace ≤
        (2 : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) - 1) +
          (1 + (2 * (k : ℝ) * ((n : ℝ) - 1)) / ((n : ℝ) * ((k : ℝ) - 1))) *
            (((n : ℝ) - 2) / ((k : ℝ) - 2)) :=
  milestoneE_equal_energy_cpqr_three_trace A hA hE hk hn

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hE : ∀ i j : Fin n, colInner A i i = colInner A j j)
    (hk : k = 3) (hn : 0 < n) :
    (cpqrSet A).card = 3 ∧
      (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        (5 : ℝ) * (n : ℝ) - 12 + 6 / (n : ℝ) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            ((5 : ℝ) * (n : ℝ) - 12 + 6 / (n : ℝ)) :=
  milestoneE_equal_energy_cpqr_k3 A hA hE hk hn

example {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ m : ℕ, 2 ≤ m ∧
      ∃ A : Matrix (Fin (wideDim m)) (Fin (wideWidth m)) ℝ,
        A * Aᵀ = 1 ∧
        cpqrSet A = widePrefix (wideWidth m) (wideDim m) ∧
        ∃ jMin jMax : Fin (wideWidth m),
          τ * (∑ i, A i jMin ^ 2) < ∑ i, A i jMax ^ 2 ∧
          (8 * ((wideDim m : ℕ) : ℝ)) * (∑ i, A i jMin ^ 2) < ∑ i, A i jMax ^ 2 := by
  obtain ⟨m, hm, A, horth, hcpqr, jMin, jMax, hτe, h8⟩ :=
    milestoneE_wide_leverage_escape hτ
  refine ⟨m, hm, A, ?_, ?_, jMin, jMax, ?_, ?_⟩
  · simpa [OrthogonalRows] using horth
  · simpa [wideDim] using hcpqr
  · simpa [residualSq_empty] using hτe
  · have hcoeff :
        (8 * ((wideDim m : ℕ) : ℝ)) * residualSq A ∅ jMin < residualSq A ∅ jMax := h8
    simpa [residualSq_empty] using hcoeff

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    ∀ i j : Fin n, i ≠ j →
      (selectedColGram A {i, j}).det ≠ 0 ∧
        ((selectedColGram A {i, j})⁻¹).trace ≤
          (2 : ℝ) * τ ^ 2 * (n : ℝ) / ((k : ℝ) * (1 - ρ ^ 2)) :=
  milestoneE_joint_pair_inv_trace A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    ∃ j0 j1 : Fin n, j0 ≠ j1 ∧
      cpqrIterate A 2 = {j0, j1} ∧
      (selectedColGram A (cpqrIterate A 2)).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A 2))⁻¹).trace ≤
        (2 : ℝ) * τ ^ 2 * (n : ℝ) / ((k : ℝ) * (1 - ρ ^ 2)) :=
  milestoneE_joint_cpqr_prefix_trace A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j))
    (x : Fin (cpqrIterate A 2).card → ℝ) :
    ((k : ℝ) * (1 - ρ ^ 2)) / ((2 : ℝ) * τ ^ 2 * (n : ℝ)) * vecEnergy x ≤
      vecEnergy (selectedCols A (cpqrIterate A 2) *ᵥ x) :=
  milestoneE_joint_cpqr_prefix_rayleigh A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh x

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 3 ≤ k) (hn : 2 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (selectedColGram A (cpqrIterate A 3)).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A 3))⁻¹).trace ≤
        (2 : ℝ) * τ ^ 2 * (n : ℝ) / ((k : ℝ) * (1 - ρ ^ 2)) +
          (1 + (2 : ℝ) * τ ^ 3 / (1 - ρ ^ 2)) *
            (((n : ℝ) - 2) / ((k : ℝ) - 2)) :=
  milestoneE_joint_cpqr_three_trace A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : k = 3) (hn : 0 < n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (cpqrSet A).card = 3 ∧
      (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        (2 : ℝ) * τ ^ 2 * (n : ℝ) / ((3 : ℝ) * (1 - ρ ^ 2)) +
          (1 + (2 : ℝ) * τ ^ 3 / (1 - ρ ^ 2)) * ((n : ℝ) - 2) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            ((2 : ℝ) * τ ^ 2 * (n : ℝ) / ((3 : ℝ) * (1 - ρ ^ 2)) +
              (1 + (2 : ℝ) * τ ^ 3 / (1 - ρ ^ 2)) * ((n : ℝ) - 2)) :=
  milestoneE_joint_cpqr_k3 A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh

example {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (ht1 : 1 ≤ t) (htk : t < k) (htn : t < n) (τ B : ℝ)
    (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (htr : ((selectedColGram A (cpqrIterate A t))⁻¹).trace ≤ B) :
    (selectedColGram A (cpqrIterate A (t + 1))).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A (t + 1)))⁻¹).trace ≤
        B + (1 + (τ * (k : ℝ) / (n : ℝ)) * B) *
          (((n : ℝ) - t) / ((k : ℝ) - t)) :=
  milestoneE_joint_cpqr_step A hA ht1 htk htn τ B hτ hB hlev htr

example {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (ht1 : 1 ≤ t) (htk : t < k) (htn : t < n) (τ B : ℝ)
    (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (htr : ((selectedColGram A (cpqrIterate A t))⁻¹).trace ≤ B) :
    (selectedColGram A (cpqrIterate A (t + 1))).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A (t + 1)))⁻¹).trace ≤
        (1 + (τ * (k : ℝ) / (n : ℝ)) * B) *
          (((n : ℝ) - t) / ((k : ℝ) - t)) :=
  milestoneE_joint_cpqr_step_tight A hA ht1 htk htn τ B hτ hB hlev htr

example {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j))
    (ht2 : 2 ≤ t) (htk : t ≤ k) :
    (selectedColGram A (cpqrIterate A t)).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A t))⁻¹).trace ≤
        jointTraceBound k n τ ρ t ∧
      ∀ x : Fin (cpqrIterate A t).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrIterate A t) *ᵥ x) *
            jointTraceBound k n τ ρ t :=
  milestoneE_joint_cpqr_trace_bound A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh ht2 htk

example {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (τ ρ : ℝ) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hlev : ∀ i j : Fin n, residualSq A ∅ i ≤ τ * residualSq A ∅ j)
    (hcoh : ∀ i j : Fin n, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j))
    (ht2 : 2 ≤ t) (htk : t ≤ k) :
    (selectedColGram A (cpqrIterate A t)).det ≠ 0 ∧
      ((selectedColGram A (cpqrIterate A t))⁻¹).trace ≤
        jointTraceBoundTight k n τ ρ t ∧
      ∀ x : Fin (cpqrIterate A t).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrIterate A t) *ᵥ x) *
            jointTraceBoundTight k n τ ρ t :=
  milestoneE_joint_cpqr_trace_bound_tight A hA hk hn τ ρ hτ hρ0 hρ hlev hcoh ht2 htk

example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hlev : ∀ i j : Fin k, residualSq A ∅ i ≤ residualSq A ∅ j)
    (hcoh : ∀ i j : Fin k, i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (cpqrSet A).card = k ∧
      (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        (k : ℝ) - 2 + 2 / (1 - ρ ^ 2) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            ((k : ℝ) - 2 + 2 / (1 - ρ ^ 2)) :=
  milestoneE_joint_square_equal_trace A hA hk ρ hρ0 hρ hlev hcoh

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 2 ≤ k ∧
      C * ((k + k + 1 : ℕ) : ℝ) ^ (2 * d) <
        jointTraceBoundTight k k (2 : ℝ) (0 : ℝ) k :=
  milestoneE_joint_trace_majorant_not_polynomial d hC

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 2 ≤ k ∧
      C * ((2 * k + k + 1 : ℕ) : ℝ) ^ (2 * d) <
        jointTraceBoundTight k (2 * k) (1 : ℝ) (0 : ℝ) k :=
  milestoneE_joint_equal_majorant_not_polynomial d hC

example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : OrthogonalRows A) :
    cpqrSet A = Finset.univ ∧
      selectedColGram A (cpqrSet A) = 1 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace = (k : ℝ) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) =
          vecEnergy x :=
  milestoneE_square_cpqr_trace_eq A hA

example {k : ℕ}
    (A : Matrix (Fin k) (Fin (k + 1)) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hlev : ∀ i j : Fin (k + 1), residualSq A ∅ i ≤ residualSq A ∅ j)
    (hcoh : ∀ i j : Fin (k + 1), i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) +
          2 * (k : ℝ) / (1 - ρ ^ 2) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            (((k : ℝ) + 1) * ((k : ℝ) + 2) +
              2 * (k : ℝ) / (1 - ρ ^ 2)) :=
  milestoneE_joint_codim_one_trace A hA hk ρ hρ0 hρ hlev hcoh

example {k : ℕ}
    (A : Matrix (Fin k) (Fin (k + 2)) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hlev : ∀ i j : Fin (k + 2), residualSq A ∅ i ≤ residualSq A ∅ j)
    (hcoh : ∀ i j : Fin (k + 2), i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        ((k : ℝ) - 1) * ((k : ℝ) + 2) / (1 - ρ ^ 2) +
          ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 6 - 1 ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            (((k : ℝ) - 1) * ((k : ℝ) + 2) / (1 - ρ ^ 2) +
              ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 6 - 1) :=
  milestoneE_joint_codim_two_trace A hA hk ρ hρ0 hρ hlev hcoh

example {k r : ℕ}
    (A : Matrix (Fin k) (Fin (k + r)) ℝ) (hA : OrthogonalRows A)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hlev : ∀ i j : Fin (k + r), residualSq A ∅ i ≤ residualSq A ∅ j)
    (hcoh : ∀ i j : Fin (k + r), i ≠ j →
      |colInner A i j| ≤
        ρ * Real.sqrt (residualSq A ∅ i) * Real.sqrt (residualSq A ∅ j)) :
    (selectedColGram A (cpqrSet A)).det ≠ 0 ∧
      ((selectedColGram A (cpqrSet A))⁻¹).trace ≤
        (2 * ((k : ℝ) + r) ^ (r + 1) / (1 - ρ ^ 2) +
            (k : ℝ) * ((k : ℝ) + r) ^ r) /
          (Nat.factorial r : ℝ) ∧
      ∀ x : Fin (cpqrSet A).card → ℝ,
        vecEnergy x ≤
          vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) *
            ((2 * ((k : ℝ) + r) ^ (r + 1) / (1 - ρ ^ 2) +
                (k : ℝ) * ((k : ℝ) + r) ^ r) /
              (Nat.factorial r : ℝ)) :=
  milestoneE_joint_fixed_codim_trace A hA hk hr ρ hρ0 hρ hlev hcoh

example (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 2 ≤ k ∧
      C * ((2 * k + k + 1 : ℕ) : ℝ) ^ (2 * d) <
        (2 * ((k : ℝ) + k) ^ (k + 1) +
            (k : ℝ) * ((k : ℝ) + k) ^ k) /
          (Nat.factorial k : ℝ) :=
  milestoneE_joint_fixed_codim_bound_not_polynomial d hC

/-!
The consumers below keep extra hypotheses. They are not outcome 1.
-/

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ((pivotGram A hA)⁻¹).trace ≤
      ((n : ℝ) - k + 1) * ((4 : ℝ)^k + 6*k - 1) / 9 :=
  milestoneE_pivot_gram_inv_trace_le A hA

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hbi : gsUBidiagonal A hA) :
    ((pivotGram A hA)⁻¹).trace ≤
      ((k : ℝ) * (k + 1) / 2) * ((n : ℝ) - k + 1) :=
  milestoneE_bidiagonal_U_inv_trace_le A hA hbi

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hb : gsUColumnBudget A hA) :
    ((pivotGram A hA)⁻¹).trace ≤
      ((k : ℝ) * (k + 1) / 2) * ((n : ℝ) - k + 1) :=
  milestoneE_column_budget_inv_trace_le A hA hb

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (x : Fin (cpqrSet A).card → ℝ) :
    vecEnergy x ≤
      (k : ℝ) * (n.choose k : ℝ) *
        vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) :=
  milestoneE_cpqr_inv_energy_le_choose A hA x

example {k n d : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hd : MinDimLe k n d) (x : Fin (cpqrSet A).card → ℝ) :
    vecEnergy x ≤
      (k : ℝ) * (n : ℝ) ^ d *
        vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) :=
  milestoneE_cpqr_inv_energy_le_of_minDim A hA hd x

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∑ J ∈ (univ : Finset (Fin n)).powersetCard k, volumeWeight A J * selectedInvTrace A J ≤
      (k : ℝ) * ((n : ℝ) - k + 1) :=
  milestoneD_paperlib_actual_expected_inv_trace_le A hA

example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : OrthogonalRows A) (heq : EqualVolumeBases A)
    (x : Fin (cpqrSet A).card → ℝ) :
    vecEnergy x ≤ (1 + (k : ℝ) * (n - k : ℕ)) *
      vecEnergy (selectedCols A (cpqrSet A) *ᵥ x) :=
  milestoneE_cpqr_inverse_energy_le_of_equalVolumeBases A hA heq x

open scoped MatrixOrder in
example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : 0 < (A * Aᵀ).det) :
    normalizedRowInvExpectation A ≤ ((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ)⁻¹ :=
  milestoneD_normalizedRowInvExpectation_le A hA

open Classical in
example {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
        (fun H => (hybridRefinedSet A H).card = k ∧
          ∀ y : Fin k → ℝ,
            vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
              vecEnergy ((selectedCols A (hybridRefinedSet A H))ᵀ *ᵥ y)),
      reverseEndpointMass A (n - m) univ H :=
  milestoneD_hybrid_volume_refinement_good_mass A hA hkm hmn hδ

example {R S : Type*} [CommRing R] [CommRing S]
    {k n : ℕ} (f : R →+* S) (A : Matrix (Fin k) (Fin n) R)
    (J : Finset (Fin n)) :
    (volumeWeightedInvGram A J).map f = volumeWeightedInvGram (A.map f) J :=
  milestoneD_map_volumeWeightedInvGram f A J

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : Aᵀ.rank = k) :
    (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      (PaperLib.ProbabilityTheory.volumeSamplingPMF A k
        (by rw [← Matrix.rank_transpose A, hA]) J).toReal • selectedRowInvGram A J) +
    (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
      if volumeWeight A J = 0 then (A * Aᵀ).det⁻¹ • volumeWeightedInvGram A J else 0) =
    ((n + 1 - k : ℕ) : ℝ) • (A * Aᵀ)⁻¹ :=
  milestoneD_paperlib_dpp_invGram_add_singular_eq A hA

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : Aᵀ.rank = k)
    (hA : (A * Aᵀ).det ≠ 0) {ε : ℝ} (hε : ε < 1)
    (hclose : ApproxOrthogonalRows A ε) :
    spectralNorm (normalizedRowInvExpectation A +
      (∑ J ∈ (univ : Finset (Fin n)).powersetCard k,
        if volumeWeight A J = 0 then (A * Aᵀ).det⁻¹ • volumeWeightedInvGram A J else 0) -
      ((n + 1 - k : ℕ) : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ≤
        ((n + 1 - k : ℕ) : ℝ) * (ε / (1 - ε)) :=
  milestoneD_normalizedRowInvExpectation_perturbation_with_defect A hr hA hε hclose

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {H J : Finset (Fin n)} (hJH : J ⊆ H)
    (hinterp : ∀ j ∈ H, ∃ c : J → ℝ,
      (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (y : Fin k → ℝ) :
    retainedTransposeEnergy A H y ≤
      (1 + (J.card : ℝ) * ((H.card - J.card : ℕ) : ℝ)) *
        vecEnergy ((selectedCols A J)ᵀ *ᵥ y) :=
  milestoneD_retainedTransposeEnergy_le_of_interpolation A hJH hinterp y

example (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Matrix (Fin 1) (Fin 3) ℝ,
      OrthogonalRows A ∧
      0 < reverseEndpointMass A 1 univ ({0, 1} : Finset (Fin 3)) ∧
      ∀ j ∈ ({0, 1} : Finset (Fin 3)), |A 0 j| < ε :=
  milestoneD_exists_small_positive_stopped_panel ε hε

example {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) ℝ} {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin n) ℝ}
    (hQR : A.IsColPivotedQR π Q R) (hkn : k ≤ n) :
    volumeWeight A (paperlibPivotPrefix hkn π) =
      ∏ i : Fin k, (R i (Fin.castLE hkn i)) ^ 2 :=
  milestoneE_paperlibPivotPrefix_volume_eq_prod_sq hQR hkn

example {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) ℝ} (hA : OrthogonalRows A) {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin k) (Fin k) ℝ} {R : Matrix (Fin k) (Fin n) ℝ}
    (hQR : A.IsColPivotedQR π Q R)
    (hprefix : paperlibPivotPrefix (orthogonalRows_le A hA) π = cpqrSet A) :
    (∏ i : Fin k, residualSq A (cpqrIterate A i) (cpqrChosen A hA i i.isLt)) =
      ∏ i : Fin k, (R i (Fin.castLE (orthogonalRows_le A hA) i)) ^ 2 :=
  milestoneE_cpqr_residual_prod_eq_paperlib_diag_prod hA hQR hprefix

example {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    {J : Finset (Fin n)} {j l : Fin n} (hj : cpqrPivot A J = some j)
    (hl : l ∉ J) (htie : residualSq A J l = residualSq A J j) : j ≤ l :=
  milestoneE_cpqrPivot_le_of_tie hj hl htie

example :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (hA : OrthogonalRows A)
      (π : Equiv.Perm (Fin 2)) (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (R : Matrix (Fin 1) (Fin 2) ℝ),
      A.IsColPivotedQR π Q R ∧
      residualSq A ∅ 0 = residualSq A ∅ 1 ∧
      paperlibPivotPrefix (orthogonalRows_le A hA) π ≠ cpqrSet A :=
  milestoneE_exists_paperlibPivotPrefix_ne_cpqrSet_of_tie

open MeasureTheory in
example {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (heq : EqualVolumeBases A)
    (J : Finset (Fin n)) (hJ : J.card = k) (hdet : (colsSubmatrix A J hJ).det ≠ 0) :
    (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹ ≤
      (colsSubmatrix A J hJ).singularValue (k - 1) :=
  milestoneE_sigmaMin_basis_ge_of_equalVolumeBases hk A hA heq J hJ hdet

open MeasureTheory in
example {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (heq : EqualVolumeBases A) :
    let hdet : 0 < (Aᵀᵀ * Aᵀ).det := by
      rw [Matrix.transpose_transpose, show A * Aᵀ = 1 from hA, Matrix.det_one]
      exact zero_lt_one
    (Aᵀ.volumeSamplingPMF hdet).toMeasure.real
      {S | (Aᵀ.rowSetSubmatrix S).singularValue (k - 1) <
        (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹} = 0 :=
  milestoneD_sigmaMin_volume_bad_mass_eq_zero_of_equalVolumeBases hk A hA heq

open MeasureTheory in
example {k n : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω)
    (A : Ω → Matrix (Fin k) (Fin n) ℝ) (hA : ∀ ω, OrthogonalRows (A ω)) :
    let score (ω : Ω) :=
      (colsSubmatrix (A ω) (cpqrSet (A ω)) (cpqrSet_card_eq _ (hA ω))).singularValue (k - 1)
    (p.map score).toMeasure.real (Set.Iio (Real.sqrt (1 + (k : ℝ) * (n - k : ℕ)))⁻¹) ≤
      p.toMeasure.real {ω | ¬ EqualVolumeBases (A ω)} :=
  milestoneE_sigmaMin_cpqr_bad_mass_le_non_equalVolumeBases hk p A hA

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ)
      (R : Matrix (Fin k) (Fin n) ℝ),
      A.IsColPivotedQR π Q R ∧
      (∀ i : Fin k, π (Fin.castLE (orthogonalRows_le A hA) i) = cpqrChosen A hA i i.isLt) ∧
      (∀ (t : ℕ) (ht : t ≤ k),
        paperlibPivotPrefix (ht.trans (orthogonalRows_le A hA)) π = cpqrIterate A t) ∧
      (∀ i : Fin k, (R i (Fin.castLE (orthogonalRows_le A hA) i)) ^ 2 =
        residualSq A (cpqrIterate A i) (cpqrChosen A hA i i.isLt)) :=
  milestoneE_exists_paperlibQR_following_cpqr A hA

-- The existing product comparison can be used with the constructed witnesses.
example {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) :
    ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ)
      (R : Matrix (Fin k) (Fin n) ℝ),
      A.IsColPivotedQR π Q R ∧
      (∏ i : Fin k, residualSq A (cpqrIterate A i) (cpqrChosen A hA i i.isLt)) =
        ∏ i : Fin k, (R i (Fin.castLE (orthogonalRows_le A hA) i)) ^ 2 := by
  obtain ⟨π, Q, R, hQR, _, hprefix, _⟩ := milestoneE_exists_paperlibQR_following_cpqr A hA
  exact ⟨π, Q, R, hQR,
    milestoneE_cpqr_residual_prod_eq_paperlib_diag_prod hA hQR (hprefix k le_rfl)⟩

-- There need not be any pivots, including when the entire frame is empty.
example (n : ℕ) (A : Matrix (Fin 0) (Fin n) ℝ) :
    ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin 0) (Fin 0) ℝ)
      (R : Matrix (Fin 0) (Fin n) ℝ),
      A.IsColPivotedQR π Q R ∧ paperlibPivotPrefix (Nat.zero_le n) π = ∅ := by
  have hA : OrthogonalRows A := by
    change A * Aᵀ = 1
    exact Matrix.ext fun i _ => Fin.elim0 i
  obtain ⟨π, Q, R, hQR, _, hprefix, _⟩ := milestoneE_exists_paperlibQR_following_cpqr A hA
  exact ⟨π, Q, R, hQR, by simpa only [cpqrIterate] using hprefix 0 le_rfl⟩

-- Square identity frames consume the full ordered factorization, with no suffix.
example (k : ℕ) :
    ∃ (π : Equiv.Perm (Fin k)) (Q R : Matrix (Fin k) (Fin k) ℝ),
      (1 : Matrix (Fin k) (Fin k) ℝ).IsColPivotedQR π Q R ∧
      paperlibPivotPrefix (le_refl k) π = univ := by
  let A : Matrix (Fin k) (Fin k) ℝ := 1
  have hA : OrthogonalRows A := by simp [A, OrthogonalRows]
  obtain ⟨π, Q, R, hQR, _, hprefix, _⟩ := milestoneE_exists_paperlibQR_following_cpqr A hA
  refine ⟨π, Q, R, hQR, ?_⟩
  have hc := (cpqrSet A).eq_univ_of_card (by simpa using cpqrSet_card_eq A hA)
  exact (hprefix k le_rfl).trans hc

open Classical in
example {k n m : ℕ}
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
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H :=
  milestoneD_certified_refinement_good_mass A hA hkm hmn select hcert hδ

open Classical in
-- A refinement that always reports failure returns no good mass.
example {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ - (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n - m) univ H) ≤ 0 := by
  have h := milestoneD_certified_refinement_good_mass A hA hkm hmn (fun _ => none)
    (by intro H J _ h; cases h) hδ
  simpa using h

open Classical in
-- A total certified refiner incurs no failure deduction.
example {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Finset (Fin n))
    (hcert : ∀ H, H.card = m →
      (select H).card = k ∧ select H ⊆ H ∧ ∀ j ∈ H, ∃ c : select H → ℝ,
        (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : select H, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤
        (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
          vecEnergy ((selectedCols A (select H))ᵀ *ᵥ y)),
      reverseEndpointMass A (n - m) univ H := by
  have h := milestoneD_certified_refinement_good_mass A hA hkm hmn
    (fun H => some (select H)) (by intro H J hc hs; cases hs; exact hcert H hc) hδ
  simpa using h

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ S) (hfast : 2 * k < S.card) (hV : 0 < retainedVolume A S) :
    stoppedProposalAcceptance k S.card * reverseDeleteProb A S i =
      reverseDeletionScore A S i / (S.card : ℝ) :=
  milestoneD_stoppedProposalAcceptance_mul_reverseDeleteProb A S hi hfast hV

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (m B r : ℕ) (S H : Finset (Fin n)) :
    budgetedReverseEndpointMass A m B r S H =
      (1 - stoppedProposalFailure k m B r) * reverseEndpointMass A r S H :=
  milestoneD_budgeted_reverse_endpoint_factor A m B r S H

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (B : ℕ) :
    1 - (∑ H : Finset (Fin n), budgetedReverseEndpointMass A m B (n - m) univ H) ≤
      2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1) :=
  milestoneD_budgeted_stopped_missing_mass_le A hA hkm hmn B

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (B : ℕ)
    (event : Finset (Finset (Fin n))) :
    (∑ H ∈ event, reverseEndpointMass A (n - m) univ H) -
        2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
      ∑ H ∈ event, budgetedReverseEndpointMass A m B (n - m) univ H :=
  milestoneD_budgeted_stopped_event_mass_ge A hA hkm hmn B event

-- End-to-end guarantee with both proposal exhaustion and refinement failure.
open Classical in
example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ 1) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) / δ
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) -
        2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ))) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)),
        budgetedReverseEndpointMass A m B (n - m) univ H := by
  exact (sub_le_sub_right
    (milestoneD_certified_refinement_good_mass A hA hkm hmn select hcert hδ) _).trans
    (milestoneD_budgeted_stopped_event_mass_ge A hA hkm hmn B _)

-- Stopped panels and certified exchanges

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) :
    (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H • (retainedGram A H)⁻¹) + (((((n - k).choose (m - k) : ℕ) : ℝ))⁻¹ • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
        if retainedVolume A H = 0 then (retainedGram A H).adjugate else 0) =
      (((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) :=
  milestoneD_stopped_invGram_add_singular_eq A hA hkm hmn

open scoped MatrixOrder in
example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hkm : k ≤ m) : 0 ≤ (((((n - k).choose (m - k) : ℕ) : ℝ))⁻¹ • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
        if retainedVolume A H = 0 then (retainedGram A H).adjugate else 0) :=
  milestoneD_panelDefect_nonneg A hkm

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n) :
    ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H * (retainedGram A H)⁻¹.trace ≤
      (k : ℝ) * ((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ) :=
  milestoneD_stopped_expected_inv_trace_le A hA hkm hmn

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n) :
    (∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
      reverseEndpointMass A (n-m) univ H • (retainedGram A H)⁻¹) +
      (A * Aᵀ).det⁻¹ • (((((n - k).choose (m - k) : ℕ) : ℝ))⁻¹ • ∑ H ∈ (univ : Finset (Fin n)).powersetCard m,
        if retainedVolume A H = 0 then (retainedGram A H).adjugate else 0) =
      (((n+1-k : ℕ) : ℝ) / ((m+1-k : ℕ) : ℝ)) • (A * Aᵀ)⁻¹ :=
  milestoneD_fullRank_panel_invGram A hr hkm hmn

example (u d a b : ℝ) (hu : 0 ≤ u) (hud : u ≤ d)
    (ha : 1 ≤ a) (hb : 0 ≤ b) :
    1 + b * (d-u) + a*u ≤ (1 + a*u) * (1 + b * (d-u) / (1+u)) :=
  milestoneD_panel_tradeoff_chord u d a b hu hud ha hb

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A) (hkm : k ≤ m) (hmn : m ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ y : Fin k → ℝ, vecEnergy y ≤ (1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ)) * retainedTransposeEnergy A H y),
      reverseEndpointMass A (n-m) univ H :=
  milestoneD_stopped_shifted_panel_good_mass A hA hkm hmn hδ

example {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := (1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ))
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H :=
  milestoneD_shifted_refinement_good_mass A hA hkm hmn select hcert hδ

example {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := (1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ))
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) -
        2 * ((n-m : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), budgetedReverseEndpointMass A m B (n-m) univ H :=
  milestoneD_budgeted_shifted_refinement_good_mass A hA hkm hmn select hcert B hδ

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {H J : Finset (Fin n)} (hJ : J.card = k)
    (hdet : (colsSubmatrix A J hJ).det ≠ 0) {f : ℝ}
    (hdone : ∀ j ∈ H, ∀ i, |((colsSubmatrix A J hJ)⁻¹ * A) i j| ≤ f) :
    ∀ j ∈ H, ∃ c : J → ℝ,
      (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1 :=
  milestoneD_terminal_interpolation A hJ hdet hdone

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {J L : Fin k → Fin n} {f : ℝ}
    (hJ : (A.submatrix id J).det ≠ 0) (hs : CoefficientSwap A f J L) :
    |(A.submatrix id J).det| * f < |(A.submatrix id L).det| :=
  milestoneD_swap_growth A hJ hs

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {s : ℕ} {f : ℝ} (hf : 1 ≤ f) (H : Finset (Fin n))
    (J : Fin (s+1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin s, CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    s + 1 ≤ H.card.choose k ∧
    |(A.submatrix id (J 0)).det| * f ^ s ≤ |(A.submatrix id (J (Fin.last s))).det| :=
  milestoneD_swap_run_bounds A hf H J hpanel hstart hstep

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {B : ℕ} {f : ℝ} (hf : 1 ≤ f) (H : Finset (Fin n))
    (hcap : H.card.choose k - 1 ≤ B)
    (J : Fin (B + 1 + 1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin (B + 1), CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    False :=
  milestoneD_swap_budget_suffices A hf H hcap J hpanel hstart hstep

example {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {s : ℕ} {f : ℝ} (hf : 1 < f) (H : Finset (Fin n))
    (J : Fin (s+1) → Fin k → Fin n)
    (hpanel : ∀ t i, J t i ∈ H)
    (hstart : (A.submatrix id (J 0)).det ≠ 0)
    (hstep : ∀ t : Fin s, CoefficientSwap A f (J t.castSucc) (J t.succ)) :
    (s : ℝ) ≤ Real.log (|(A.submatrix id (J (Fin.last s))).det| /
      |(A.submatrix id (J 0)).det|) / Real.log f :=
  milestoneD_swap_log_bound A hf H J hpanel hstart hstep

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n)
    (H : Finset (Fin n)) (hc : H.card = m) :
    reverseEndpointMass A (n - m) univ H =
      retainedVolume A H / ((((n - k).choose (m - k) : ℕ) : ℝ) * (A * Aᵀ).det) :=
  milestoneD_fullRank_stopped_mass A hr hkm hmn H hc

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0) (hkm : k ≤ m) (hmn : m ≤ n)
    (W : Matrix (Fin k) (Fin k) ℝ) (hw : W.det ≠ 0) (H : Finset (Fin n)) :
    reverseEndpointMass (W * A) (n-m) univ H = reverseEndpointMass A (n-m) univ H :=
  milestoneD_stopped_mass_mul_left A hr hkm hmn W hw H

example {k n m : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0)
    (hkm : k ≤ m) (hmn : m ≤ n) {a δ : ℝ} (ha : 0 < a)
    (hlower : ∀ x, a * vecEnergy x ≤ vecEnergy (Aᵀ *ᵥ x)) (hd : 0 < δ) :
    1 - δ ≤ ∑ H ∈ ((univ : Finset (Fin n)).powersetCard m).filter
      (fun H => ∀ x : Fin k → ℝ,
        vecEnergy x ≤ (1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ)) / a * retainedTransposeEnergy A H x),
      reverseEndpointMass A (n-m) univ H :=
  milestoneD_conditioned_panel_good_mass A hr hkm hmn ha hlower hd

example {k n m : ℕ} {f : ℝ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hr : (A * Aᵀ).det ≠ 0)
    {a : ℝ} (ha : 0 < a) (hlower : ∀ x, a * vecEnergy x ≤ vecEnergy (Aᵀ *ᵥ x))
    (hkm : k ≤ m) (hmn : m ≤ n) (select : Finset (Fin n) → Option (Finset (Fin n)))
    (hcert : ∀ {H J}, H.card = m → select H = some J →
      J.card = k ∧ J ⊆ H ∧ ∀ j ∈ H, ∃ c : J → ℝ,
        (∀ i, |c i| ≤ f) ∧ A.col j = ∑ i : J, c i • A.col i.1)
    {δ : ℝ} (hδ : 0 < δ) :
    let panels := (univ : Finset (Fin n)).powersetCard m
    let t := (1 + (k : ℝ) * (n-m : ℕ) / (((m+1-k : ℕ) : ℝ) * δ)) / a
    let w := reverseEndpointMass A (n - m) univ
    1 - δ - (∑ H ∈ panels.filter (fun H => select H = none), w H) ≤
      ∑ H ∈ panels.filter (fun H => match select H with
        | none => False
        | some J => ∀ y : Fin k → ℝ,
          vecEnergy y ≤ (t * (1 + (k : ℝ) * ((m - k : ℕ) : ℝ) * f ^ 2)) *
            vecEnergy ((selectedCols A J)ᵀ *ᵥ y)), w H :=
  milestoneD_conditioned_refinement_good_mass A hr ha hlower hkm hmn select hcert hδ
