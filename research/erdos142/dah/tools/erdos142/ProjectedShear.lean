import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142ProjectedShear

def hinge (a b c e t : ℝ) := max (a*t+b) (c*t+e)

/-- For a real transverse midpoint the maximum of two affine planes has
nonnegative midpoint surplus. -/
theorem hinge_midpoint {a b c e x y z : ℝ} (mid : x+z=2*y) :
    2*hinge a b c e y ≤ hinge a b c e x+hinge a b c e z := by
  have h1 : a*x+a*z=2*(a*y) := by rw [← mul_add,mid]; ring
  have h2 : c*x+c*z=2*(c*y) := by rw [← mul_add,mid]; ring
  unfold hinge
  rcases le_total (a*y+b) (c*y+e) with h | h
  · rw [max_eq_right h]
    linarith [le_max_right (a*x+b) (c*x+e),le_max_right (a*z+b) (c*z+e)]
  · rw [max_eq_left h]
    linarith [le_max_left (a*x+b) (c*x+e),le_max_left (a*z+b) (c*z+e)]

/-- A time lying strictly between a convex graph and its height-one-half
translate cannot have a negative integral midpoint carry. -/
theorem time_carry {hx hy hz gx gy gz : ℝ} {k : ℤ}
    (left : gx < hx) (right : gz < hz) (middle : hy < gy+1/2)
    (convex : 2*gy ≤ gx+gz) (integral : hx+hz-2*hy=(k:ℝ)) : 0 ≤ k := by
  have lo : (-1:ℝ)<(k:ℝ) := by linarith
  have ilo : (-1:ℤ)<k := by exact_mod_cast lo
  omega

/-- The primary ordering function has nonnegative surplus on an all-added
triple, including a positive time carry. -/
theorem ordering {hx hy hz x y z b : ℝ} (carry : 2*hy ≤ hx+hz)
    (flat : x+z=2*y) : 2*(hy/2-b*y) ≤ (hx/2-b*x)+(hz/2-b*z) := by
  have h : b*x+b*z=2*(b*y) := by rw [← mul_add,flat]; ring
  linarith

end Erdos142ProjectedShear

#print axioms Erdos142ProjectedShear.hinge_midpoint
#print axioms Erdos142ProjectedShear.time_carry
#print axioms Erdos142ProjectedShear.ordering
