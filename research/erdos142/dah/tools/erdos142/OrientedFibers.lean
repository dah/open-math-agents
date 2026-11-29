import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142OrientedFibers

/-- A positive midpoint cannot have a negative carry of one half in the lifted
ordinate when the two endpoints have opposite signs. -/
theorem positive_midpoint {hp hn hy p z y : ℝ} (times : hp+hn=2*hy)
    (pos : (hp-1/2)/2 < p) (neg : z < hn/2)
    (mid : y < hy/2) (cap : hn ≤ 3/4) :
    2*y-1/2 < p+(1/2-z) := by linarith

/-- The negative midpoint uses the fixed lower magnitude and the width of the
time slab to exclude the same carry. -/
theorem negative_midpoint {hp hn p z y margin : ℝ}
    (pos : (hp-1/2)/2 < p) (neg : z < hn/2)
    (mid : 1/8+margin < y) (slab : hn-hp ≤ 4*margin) :
    2*(1/2-y)-1/2 < p+(1/2-z) := by linarith

/-- Completed-square certificate for the Hessian of the weighted energy.
On a time slab w=(h-L)(R-h), with absolute derivative at most one. -/
theorem energy_hessian {w g u a b : ℝ} (wmax : w ≤ 1/4) (gmax : g^2 ≤ 1)
    (umax : u^2 ≤ 1/4) :
    a^2+w^2*b^2 ≤ (16+(2*g^2-4*w)*u^2)*a^2+8*w*g*u*a*b+2*w^2*b^2 := by
  have coef : 4*w+14*g^2 ≤ 15 := by linarith
  have bound := mul_le_mul_of_nonneg_right coef (sq_nonneg u)
  have term := mul_le_mul_of_nonneg_right (show 1 ≤ 16-(4*w+14*g^2)*u^2 by linarith)
    (sq_nonneg a)
  nlinarith only [term,sq_nonneg (w*b+4*g*u*a)]

end Erdos142OrientedFibers

#print axioms Erdos142OrientedFibers.positive_midpoint
#print axioms Erdos142OrientedFibers.negative_midpoint
#print axioms Erdos142OrientedFibers.energy_hessian
