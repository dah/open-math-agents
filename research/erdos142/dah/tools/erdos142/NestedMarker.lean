import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos142NestedMarker

/-- For a forbidden carry the two ordinary times sum to 2*l-h.
Both low endpoints, or one low and one high, obey the stated affine bounds. -/
theorem bad_carry_impossible {v l h d tx tz ux uz sep : ℝ}
    (times : tx+tz=2*l-h) (safe : 2*|d| ≤ v*h)
    (radii : |ux|+|uz| < sep+v*((tx-l)+(tz-l))/2)
    (distance : sep ≤ |ux|+|uz|+|d|) : False := by
  have sum : (tx-l)+(tz-l) = -h := by linarith
  rw [sum,mul_neg] at radii
  linarith

/-- With a mixed ordinary point wrapping into the low band, the extra negative
side of the first domain forces the transverse shift below the lower center.
Transverse variables are normalized by the slope. -/
theorem wrapped_low_shift {l hy hz dy dz : ℝ}
    (wrap : l-hy+hz/2 < -1/2)
    (side : dy < -(hy-1/2)/2) (margin : 2*|dz| < hz) :
    dy-dz/2 < -l/2 := by
  linarith [neg_le_abs dz]

theorem wrapped_low_sheet {l hy hz qz γ : ℝ}
    (cap : hy < 1/2+l+γ/2) (wrap : l-hy+hz/2 < -1/2)
    (margin : qz < hz) : qz < γ := by linarith

/-- The two affine inner bands lie entirely in the safe doubled-ordinate cone. -/
theorem fits_inner_cone {v t k b h d : ℝ}
    (move : h=t+b) (align : v*(b+k)=1/2)
    (width : 2*|d| < 1/2+v*(t-k)) : 2*|d| < v*h := by
  rw [move]
  nlinarith

/-- Each deleted-threshold pair has an endpoint in the deletion. -/
theorem some_endpoint {fx fz h R : ℝ} (cost : fx+fz ≤ h) (bound : h ≤ R) :
    fx ≤ R/2 ∨ fz ≤ R/2 := by
  by_cases e : fx ≤ R/2
  · exact Or.inl e
  · exact Or.inr (by linarith)

end Erdos142NestedMarker

#print axioms Erdos142NestedMarker.bad_carry_impossible
#print axioms Erdos142NestedMarker.wrapped_low_shift
#print axioms Erdos142NestedMarker.wrapped_low_sheet
#print axioms Erdos142NestedMarker.fits_inner_cone
#print axioms Erdos142NestedMarker.some_endpoint
