import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142RationalLifts

open Finset Matrix

/-- Distinct positive distances to the left and to the right of a node in [0,L]
are represented by their predecessors in the two initial segments. -/
theorem factorial_for_nodes {L i : ℕ} (hi : i ≤ L) (a b : Finset ℕ)
    (ha : a ⊆ range i) (hb : b ⊆ range (L - i)) :
    (∏ j ∈ a, (j+1)) * (∏ j ∈ b, (j+1)) ∣ L.factorial := by
  have left := Finset.prod_dvd_prod_of_subset a (range i) (fun j => j+1) ha
  have right := Finset.prod_dvd_prod_of_subset b (range (L-i)) (fun j => j+1) hb
  rw [prod_range_add_one_eq_factorial] at left right
  exact (mul_dvd_mul left right).trans (Nat.factorial_mul_factorial_dvd_factorial hi)

/-- The adjugate transfers errors in a system of same-cell differences back to
coefficient errors. The identity also applies to rational or integral data. -/
theorem coefficient_error {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (a r z : Fin d → ℝ) (hz : B *ᵥ a = B *ᵥ r + z) :
    B.det • (a - r) = B.adjugate *ᵥ z := by
  have hz' : B *ᵥ (a-r) = z := by rw [mulVec_sub, hz]; abel
  rw [← hz', mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- A margin in the scaled cell keeps a perturbed rational value on its branch. -/
theorem stable_cell (scale x y margin : ℝ)
    (hl : margin < Int.fract (scale*x)) (hr : Int.fract (scale*x) < 1-margin)
    (nearby : |scale*y-scale*x| < margin) : ⌊scale*y⌋ = ⌊scale*x⌋ := by
  apply Int.floor_eq_iff.mpr
  unfold Int.fract at hl hr
  constructor <;> linarith [(abs_lt.mp nearby).1,(abs_lt.mp nearby).2]

end Erdos142RationalLifts

#print axioms Erdos142RationalLifts.factorial_for_nodes
#print axioms Erdos142RationalLifts.coefficient_error
#print axioms Erdos142RationalLifts.stable_cell
