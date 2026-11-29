import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Erdos142CoupledSums

open scoped BigOperators

/-- Summation by parts for the squares of the upper-level cardinalities. -/
theorem squares_telescope (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j+1 : ℕ) : ℝ)^2 * (w j-w (j+1))) + (n : ℝ)^2*w n =
    ∑ j ∈ Finset.range n, (2*(j : ℝ)+1)*w j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ←ih]
    push_cast
    ring

end Erdos142CoupledSums
