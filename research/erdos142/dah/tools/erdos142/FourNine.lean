import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142FourNine

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A complete order-three coset, or six successive points at an invertible
step. The two shapes support the two cancellations below. -/
theorem six_shapes : ∀ s : Finset (Fin 9), 6 ≤ s.card →
    (∃ x : Fin 9, x ∈ s ∧ x+3 ∈ s ∧ x+6 ∈ s) ∨
    (∃ x d : Fin 9, d.val % 3 ≠ 0 ∧
      ∀ j : Fin 6, x + (j.castLE (by decide : 6 ≤ 9))*d ∈ s) := by decide +kernel

theorem order_three (a b c : ℝ)
    (one : 0 < a+a-b-c) (two : 0 ≤ b+b-c-a) (three : 0 ≤ c+c-a-b) :
    False := by linarith

theorem six_consecutive (a b c d e f : ℝ)
    (one : 0 < a+d-b-c) (two : 0 ≤ c+f-d-e) (three : 0 ≤ b+e-f-a) :
    False := by linarith

end Erdos142FourNine

#print axioms Erdos142FourNine.six_shapes
#print axioms Erdos142FourNine.order_three
#print axioms Erdos142FourNine.six_consecutive
