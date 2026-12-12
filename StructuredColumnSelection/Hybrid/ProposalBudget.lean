import StructuredColumnSelection.VolumeSampling

namespace StructuredColumnSelection

open Finset

/-- Acceptance probability at a width still above the target. The dense
stage accepts one deletion per proposal. -/
noncomputable def stoppedProposalAcceptance (k s : ℕ) : ℝ :=
  if 2 * k < s then ((s - k : ℕ) : ℝ) / (s : ℝ) else 1

private theorem stoppedProposalAcceptance_bounds (k s : ℕ) :
    1 / 2 ≤ stoppedProposalAcceptance k s ∧ stoppedProposalAcceptance k s ≤ 1 := by
  unfold stoppedProposalAcceptance
  split_ifs with h
  · have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    constructor
    · apply (le_div_iff₀ hs).mpr
      have htwo : (s : ℝ) ≤ 2 * ((s - k : ℕ) : ℝ) := by
        exact_mod_cast (show s ≤ 2 * (s - k) by omega)
      linarith
    · exact (div_le_one hs).mpr (by exact_mod_cast Nat.sub_le s k)
  · norm_num

/-- Averaging the solve-based rejection score over the uniformly proposed
column gives the width-only acceptance probability on a positive parent. -/
theorem stoppedProposalAcceptance_eq_score_average {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n))
    (hfast : 2 * k < S.card) (hV : 0 < retainedVolume A S) :
    stoppedProposalAcceptance k S.card =
      (∑ i ∈ S, reverseDeletionScore A S i) / (S.card : ℝ) := by
  have hsum : ∑ i ∈ S, reverseDeletionScore A S i = ((S.card - k : ℕ) : ℝ) := by
    calc
      _ = ∑ i ∈ S, retainedVolume A (S.erase i) / retainedVolume A S :=
        sum_congr rfl fun _ hi => reverse_score_eq_volume_ratio A S hi hV.ne'
      _ = _ := by rw [← sum_div, reverse_deletion_mass, mul_div_cancel_right₀ _ hV.ne']
  rw [stoppedProposalAcceptance, ite_eq_left hfast, hsum]

/-- A single uniform proposal followed by its acceptance test has this
unnormalized probability of deleting the specified column. -/
theorem stoppedProposalAcceptance_mul_reverseDeleteProb {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ S) (hfast : 2 * k < S.card) (hV : 0 < retainedVolume A S) :
    stoppedProposalAcceptance k S.card * reverseDeleteProb A S i =
      reverseDeletionScore A S i / (S.card : ℝ) := by
  rw [stoppedProposalAcceptance, ite_eq_left hfast, reverseDeleteProb,
    reverse_score_eq_volume_ratio A S hi hV.ne']
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have hd : ((S.card - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show S.card - k ≠ 0 by omega)
  field_simp [hs, hd, hV.ne']

/-- Exhaustion mass for the ideal width process with a remaining proposal
budget and a remaining number of deletions. -/
noncomputable def stoppedProposalFailure (k m : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | B + 1, r + 1 =>
      let p := stoppedProposalAcceptance k (m + (r + 1))
      (1 - p) * stoppedProposalFailure k m B (r + 1) +
        p * stoppedProposalFailure k m B r

theorem stoppedProposalFailure_bounds (k m B r : ℕ) :
    0 ≤ stoppedProposalFailure k m B r ∧ stoppedProposalFailure k m B r ≤ 1 := by
  induction B generalizing r with
  | zero => cases r <;> norm_num [stoppedProposalFailure]
  | succ B ih =>
    cases r with
    | zero => norm_num [stoppedProposalFailure]
    | succ r =>
      let p := stoppedProposalAcceptance k (m + (r + 1))
      have hp := stoppedProposalAcceptance_bounds k (m + (r + 1))
      have hp0 : 0 ≤ p := by change 0 ≤ stoppedProposalAcceptance k (m + (r + 1)); linarith [hp.1]
      have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      change 0 ≤ (1 - p) * stoppedProposalFailure k m B (r + 1) +
          p * stoppedProposalFailure k m B r ∧
        (1 - p) * stoppedProposalFailure k m B (r + 1) +
          p * stoppedProposalFailure k m B r ≤ 1
      refine ⟨add_nonneg (mul_nonneg hp1 (ih _).1) (mul_nonneg hp0 (ih _).1), ?_⟩
      calc
        _ ≤ (1 - p) * 1 + p * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (ih _).2 hp1)
          (mul_le_mul_of_nonneg_left (ih _).2 hp0)
        _ = _ := by ring

/-- At least one half of the ideal proposal mass advances a deletion, so
the probability of needing more than `B` proposals is at most
`2r/(B+1)` for `r` remaining deletions. -/
theorem stoppedProposalFailure_le (k m B r : ℕ) :
    stoppedProposalFailure k m B r ≤ 2 * (r : ℝ) / ((B : ℝ) + 1) := by
  have auxiliary (b s : ℕ) :
      ((b : ℝ) + 1) * stoppedProposalFailure k m b s ≤ 2 * (s : ℝ) := by
    induction b generalizing s with
    | zero =>
      cases s with
      | zero => norm_num [stoppedProposalFailure]
      | succ s =>
        simp only [stoppedProposalFailure, Nat.cast_zero, zero_add, one_mul, Nat.cast_succ]
        linarith [Nat.cast_nonneg (α := ℝ) s]
    | succ b ih =>
      cases s with
      | zero => norm_num [stoppedProposalFailure]
      | succ r =>
        let p := stoppedProposalAcceptance k (m + (r + 1))
        have hp : 1 / 2 ≤ p ∧ p ≤ 1 := stoppedProposalAcceptance_bounds k _
        have hp0 : 0 ≤ p := by linarith [hp.1]
        have hstep : ((b : ℝ) + 1) * stoppedProposalFailure k m (b + 1) (r + 1) ≤
            2 * ((r : ℝ) + 1) - 2 * p := by
          calc
            _ = (1 - p) * (((b : ℝ) + 1) * stoppedProposalFailure k m b (r + 1)) +
                  p * (((b : ℝ) + 1) * stoppedProposalFailure k m b r) := by
              rw [stoppedProposalFailure]
              change ((b : ℝ) + 1) *
                ((1 - p) * stoppedProposalFailure k m b (r + 1) +
                  p * stoppedProposalFailure k m b r) = _
              ring
            _ ≤ (1 - p) * (2 * ((r + 1 : ℕ) : ℝ)) + p * (2 * (r : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left (ih (r + 1)) (sub_nonneg.mpr hp.2))
                (mul_le_mul_of_nonneg_left (ih r) hp0)
            _ = _ := by push_cast; ring
        have hnext := (stoppedProposalFailure_bounds k m (b + 1) (r + 1)).2
        push_cast
        nlinarith [hp.1]
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact auxiliary B r)

/-- Joint mass of reaching a target panel within the proposal budget.
A rejected proposal leaves the retained set unchanged. -/
noncomputable def budgetedReverseEndpointMass {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (m : ℕ) :
    ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → ℝ
  | 0, 0, S, H => if S = H then 1 else 0
  | 0, _ + 1, _, _ => 0
  | _ + 1, 0, S, H => if S = H then 1 else 0
  | B + 1, r + 1, S, H =>
      let p := stoppedProposalAcceptance k (m + (r + 1))
      (1 - p) * budgetedReverseEndpointMass A m B (r + 1) S H +
        p * ∑ i ∈ S, reverseDeleteProb A S i * budgetedReverseEndpointMass A m B r (S.erase i) H

/-- The time-budget event scales every endpoint by the same factor. -/
theorem budgeted_reverse_endpoint_factor {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (m B r : ℕ) (S H : Finset (Fin n)) :
    budgetedReverseEndpointMass A m B r S H =
      (1 - stoppedProposalFailure k m B r) * reverseEndpointMass A r S H := by
  induction B generalizing r S with
  | zero => cases r <;> simp [budgetedReverseEndpointMass, stoppedProposalFailure, reverseEndpointMass]
  | succ B ih =>
    cases r with
    | zero => simp [budgetedReverseEndpointMass, stoppedProposalFailure, reverseEndpointMass]
    | succ r =>
      rw [budgetedReverseEndpointMass, stoppedProposalFailure]
      simp_rw [ih]
      have hsum :
          (∑ i ∈ S, reverseDeleteProb A S i *
            ((1 - stoppedProposalFailure k m B r) * reverseEndpointMass A r (S.erase i) H)) =
          (1 - stoppedProposalFailure k m B r) * reverseEndpointMass A (r + 1) S H := by
        rw [reverseEndpointMass, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hsum]
      ring

private theorem reverse_endpoint_total_mass {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (m r : ℕ) (hkm : k ≤ m)
    (S : Finset (Fin n)) (hs : S.card = m + r) (hV : 0 < retainedVolume A S) :
    ∑ H : Finset (Fin n), reverseEndpointMass A r S H = 1 := by
  classical
  induction r generalizing S with
  | zero => simp [reverseEndpointMass]
  | succ r ih =>
    calc
      _ = ∑ i ∈ S, reverseDeleteProb A S i *
            (∑ H : Finset (Fin n), reverseEndpointMass A r (S.erase i) H) := by
        simp only [reverseEndpointMass, mul_sum]
        exact sum_comm
      _ = ∑ i ∈ S, reverseDeleteProb A S i := by
        refine sum_congr rfl fun i hi => ?_
        by_cases hz : retainedVolume A (S.erase i) = 0
        · simp [reverseDeleteProb, hz]
        · rw [ih (S.erase i) (by rw [card_erase_of_mem hi]; omega)
            (lt_of_le_of_ne (retainedVolume_nonneg A _) (Ne.symm hz)), mul_one]
      _ = 1 := reverse_transition_normalization A S (by omega) hV

/-- Total missing mass of the finite stopped sampler is bounded by the
remaining-deletion allowance divided by the proposal budget plus one. -/
theorem budgeted_stopped_missing_mass_le {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (B : ℕ) :
    1 - (∑ H : Finset (Fin n), budgetedReverseEndpointMass A m B (n - m) univ H) ≤
      2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1) := by
  simp_rw [budgeted_reverse_endpoint_factor]
  have hV : 0 < retainedVolume A univ := by rw [retainedVolume_univ A hA]; exact zero_lt_one
  rw [← mul_sum, reverse_endpoint_total_mass A m (n - m) hkm univ (by simp; omega) hV,
    mul_one, sub_sub_cancel]
  exact stoppedProposalFailure_le k m B (n - m)

/-- Passing from the ideal stopped law to the budgeted law costs at most
the proposal-exhaustion bound on any event, including good refinements. -/
theorem budgeted_stopped_event_mass_ge {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : OrthogonalRows A)
    {m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (B : ℕ)
    (event : Finset (Finset (Fin n))) :
    (∑ H ∈ event, reverseEndpointMass A (n - m) univ H) -
        2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
      ∑ H ∈ event, budgetedReverseEndpointMass A m B (n - m) univ H := by
  classical
  have hw (r : ℕ) (S H : Finset (Fin n)) : 0 ≤ reverseEndpointMass A r S H := by
    induction r generalizing S with
    | zero => simp only [reverseEndpointMass]; split_ifs <;> norm_num
    | succ r ih => exact sum_nonneg fun j _ => mul_nonneg (reverseDeleteProb_nonneg A S j) (ih _)
  let E := ∑ H ∈ event, reverseEndpointMass A (n - m) univ H
  let f := stoppedProposalFailure k m B (n - m)
  let b := 2 * ((n - m : ℕ) : ℝ) / ((B : ℝ) + 1)
  have hV : 0 < retainedVolume A univ := by rw [retainedVolume_univ A hA]; exact zero_lt_one
  have hE : E ≤ 1 := by
    rw [← reverse_endpoint_total_mass A m (n - m) hkm univ (by simp; omega) hV]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun H _ _ => hw _ _ H
  have hf : 0 ≤ f := (stoppedProposalFailure_bounds k m B (n - m)).1
  have hbound : f ≤ b := stoppedProposalFailure_le k m B (n - m)
  have hmul : f * E ≤ b := (mul_le_mul_of_nonneg_left hE hf).trans (by simpa using hbound)
  simp_rw [budgeted_reverse_endpoint_factor]
  rw [← mul_sum]
  change E - b ≤ (1 - f) * E
  nlinarith only [hmul]

end StructuredColumnSelection
