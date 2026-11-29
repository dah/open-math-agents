import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142ShearedFibers

/-- At an upward time carry the shear moves the forbidden doubled ordinate
by twice the parameter. -/
theorem shear_at_wrap {t x y z dx dy dz : ℝ} {n : ℤ}
    (times : x+z=2*y-1)
    (axes : dx+2*t*x+(dz+2*t*z)-2*(dy+2*t*y)=(n:ℝ)) :
    dx+dz=2*(dy+t)+(n:ℝ) := by
  have ht : 2*t*(x+z)=2*t*(2*y-1) := by rw [times]
  linarith only [axes,ht]

/-- The common physical shear cancels from a sum with an extra deficit unit. -/
theorem shear_at_sum {t H x z h dx dz d : ℝ} {n : ℤ}
    (times : x+z=2*H-1-h)
    (axes : dx+2*t*x+(dz+2*t*z)-
      (1/2+2*t*(2*H-1)-2*t*h-d)=(n:ℝ)) :
    dx+dz+d=1/2+(n:ℝ) := by
  have ht : 2*t*(x+z)=2*t*(2*H-1-h) := by rw [times]
  linarith only [axes,ht]

/-- Local envelopes and the inward margin exclude the negative transverse carry. -/
theorem one_sided {a zn zp un p z r e distp distn : ℝ}
    (up : 2*zp+zn ≤ 1+a) (down : zn ≤ a+2*un)
    (lower : a+e-distp < p) (upper : z ≤ zn+distn)
    (margin : distp+distn ≤ e) (mid : r≤zp ∨ r≤1/2-un) :
    2*r-1/2 < p+1/2-z := by
  rcases mid with h | h <;> linarith

/-- The ideal area separates into the slope cost and one nonnegative square
in the displacement parameter. -/
theorem shift_optimization (v d : ℝ) :
    (1-3*v/4-d)^2/6+(d+1/4-v/4)^2 =
    (5/4-v)^2/7+7/6*(d+1/4-v/4-(5/4-v)/7)^2 := by ring

end Erdos142ShearedFibers

#print axioms Erdos142ShearedFibers.shear_at_wrap
#print axioms Erdos142ShearedFibers.shear_at_sum
#print axioms Erdos142ShearedFibers.one_sided
#print axioms Erdos142ShearedFibers.shift_optimization
