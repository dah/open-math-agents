import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic

namespace Erdos142GroupMidpointLifts

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Consecutive midpoint equations force a single step, even at finite order. -/
theorem finite_progression_of_midpoints (x : ℕ → G) (k : ℕ)
    (hm : ∀ i, i + 2 < k → x (i+2) = x (i+1) + x (i+1) - x i) :
    ∀ j, j < k → x j = x 0 + j • (x 1 - x 0) := by
  have step : ∀ j, j + 1 < k → x (j+1) - x j = x 1 - x 0 := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      intro hi
      change x (i+2) - x (i+1) = x 1 - x 0
      rw [hm i hi, ← ih (by omega)]
      abel
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have d := step j hj
    rw [succ_nsmul, ← add_assoc, ← ih (by omega)]
    exact (sub_eq_iff_eq_add.mp d).trans (add_comm ..)

/-- A lifted list whose points are isolated among all candidate endpoints is a progression. -/
theorem lift_progression (f : G →+ H) (A : Set G) (x : ℕ → G) (k : ℕ)
    (inside : ∀ i, i < k → x i ∈ A)
    (isolated : ∀ i, i < k → ∀ y ∈ A, ∀ z ∈ A,
      f (y+y-z) = f (x i) → y+y-z = x i)
    (a d : H) (images : ∀ i, i < k → f (x i) = a + i • d) :
    ∀ i, i < k → x i = x 0 + i • (x 1 - x 0) := by
  apply finite_progression_of_midpoints
  intro i hi
  apply Eq.symm
  apply isolated (i+2) hi (x (i+1)) (inside _ (by omega)) (x i) (inside _ (by omega))
  rw [map_sub, map_add, images _ (by omega), images _ (by omega), images _ hi]
  simp only [succ_nsmul]
  abel

#print axioms lift_progression

end Erdos142GroupMidpointLifts
