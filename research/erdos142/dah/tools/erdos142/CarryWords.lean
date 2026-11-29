import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142CarryWords

/-- The sign needed for concavity of the relative entropy difference. -/
theorem variance_bound (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a+b-1)*(1-(a+b-1)) ≤ a*(1-a)+b*(1-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- A rectangle of digits on which the carry is zero has this area bound. -/
theorem rectangle_bound (a b q : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ q+1) : 4*a*b ≤ (q+1)^2 := by
  nlinarith [sq_nonneg (a-b), mul_nonneg (show 0 ≤ q+1-(a+b) by linarith)
    (show 0 ≤ q+1+(a+b) by linarith)]

end Erdos142CarryWords
