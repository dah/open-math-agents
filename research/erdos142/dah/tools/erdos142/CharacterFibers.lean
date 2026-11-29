import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos142CharacterFibers

/-- The endpoint cone and the excluded interval for the doubled ordinate forbid
an upward carry in the time of a modular midpoint. -/
theorem no_upward_time {v hx hy hz dx dy dz : ℝ} {n : ℤ}
    (left : 2*|dx| < v*hx) (right : 2*|dz| < v*hz)
    (window : v*(hy-1/2) ≤ |2*dy-(n:ℝ)|)
    (ordinates : dx+dz=2*dy-(n:ℝ)) : 2*hy ≠ hx+hz+1 := by
  intro wrapped
  rw [← ordinates] at window
  have times : v*hx+v*hz=2*(v*(hy-1/2)) := by
    rw [← mul_add, show hx+hz=2*hy-1 by linarith]; ring
  linarith [abs_add_le dx dz]

/-- A half-integer ordinate is incompatible with an extra unit in the sum of
the two endpoint deficits. -/
theorem no_extra_deficit {v hx hz h dx dz d : ℝ}
    (left : 2*|dx| < v*hx) (right : 2*|dz| < v*hz) (target : 2*|d| ≤ v*h)
    (separation : 1/2 ≤ |dx+dz-d|) (wrapped : v*(hx+hz+h)=1) : False := by
  have tri : |dx+dz-d| ≤ |dx|+|dz|+|d| := by
    rw [sub_eq_add_neg]
    have h := abs_add_le (dx+dz) (-d)
    rw [abs_neg] at h
    linarith [abs_add_le dx dz]
  rw [mul_add,mul_add] at wrapped
  linarith

/-- A character lift in an interval of length one half has ordinary midpoint
whenever its three representatives differ by an integral midpoint defect. -/
theorem character_midpoint {a b c : ℝ} {n : ℤ}
    (ha : |a|<1/4) (hb : |b|<1/4) (hc : |c|<1/4)
    (integral : a+c-2*b=(n:ℝ)) : a+c=2*b := by
  obtain ⟨al,au⟩ := abs_lt.mp ha
  obtain ⟨bl,bu⟩ := abs_lt.mp hb
  obtain ⟨cl,cu⟩ := abs_lt.mp hc
  have lo : (-1:ℝ) < (n:ℝ) := by linarith
  have hi : (n:ℝ) < (1:ℝ) := by linarith
  have ilo : (-1:ℤ) < n := by exact_mod_cast lo
  have ihi : n < (1:ℤ) := by exact_mod_cast hi
  have eq : n=0 := by omega
  rw [eq,Int.cast_zero] at integral
  linarith

def energy (t h u : ℝ) : ℝ := 8*h^2+(h-t)^2*u^2

/-- The weighted convexity identity accepts an arbitrary switching time. -/
theorem one_band {t m n h b : ℝ} (bound : n^2 ≤ 1/16) :
    (2*h)^2+(m-h)^2*(2*b)^2 ≤
      8*(energy t (t+m-h) (n-b)+energy t (t+m+h) (n+b)-2*energy t (t+m) n) := by
  have identity : energy t (t+m-h) (n-b)+energy t (t+m+h) (n+b)-2*energy t (t+m) n =
      (m*b+4*n*h)^2+m^2*b^2+(16-14*n^2)*h^2+2*h^2*b^2 := by unfold energy; ring
  rw [identity]
  have ht := mul_le_mul_of_nonneg_right (show 1 ≤ 16-14*n^2 by linarith) (sq_nonneg h)
  nlinarith only [ht,sq_nonneg (m*b+4*n*h),sq_nonneg ((m+h)*b),sq_nonneg (h*b),sq_nonneg h]

end Erdos142CharacterFibers

#print axioms Erdos142CharacterFibers.no_upward_time
#print axioms Erdos142CharacterFibers.no_extra_deficit
#print axioms Erdos142CharacterFibers.character_midpoint
#print axioms Erdos142CharacterFibers.one_band
