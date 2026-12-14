import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace StructuredColumnSelection

open Matrix

/-- Orthogonal-row structure for `A : ℝ^{k×n}`. -/
def OrthogonalRows {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  A * Aᵀ = 1

/-- Orthogonal-column structure for `Q : ℝ^{n×k}`. -/
def OrthogonalColumns {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- Column-Gram projector associated with `A`. -/
def ColumnProjector {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A

end StructuredColumnSelection
