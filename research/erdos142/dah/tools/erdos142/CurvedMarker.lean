import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos142CurvedMarker

/-- Transverse coordinates here are divided by the positive slope of the original block. -/
theorem nonnegative_time_carry {hx hy hz dx dy dz : ℝ} {a : ℤ}
    (ex : 2*|dx| < hx) (ez : 2*|dz| < hz) (ey : hy < 2*|dy| + 1/2)
    (ed : dx+dz=2*dy) (eh : hx+hz-2*hy=(a:ℝ)) : 0 ≤ a := by
  have tri := abs_add_le dx dz
  rw [ed, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at tri
  have bound : (-1:ℝ) < (a:ℝ) := by linarith
  have : (-1:ℤ) < a := by exact_mod_cast bound
  omega

/-- The falling edge at a negatively wrapped time excludes a mixed triple. -/
theorem negative_wrap_impossible {hy hz dy dz : ℝ}
    (ey : hy < 2*|dy|+1/2) (ez : 2*|dz| < hz)
    (fall : 2*|dy-dz/2| < hy-hz/2-1/2) : False := by
  have tri := abs_add_le (dy-dz/2) (dz/2)
  rw [sub_add_cancel, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at tri
  linarith

/-- The rising edge at a directly represented high time forces both margins to grow. -/
theorem high_growth {hy hz dy dz : ℝ} (rise : 2*|dy-dz/2| < hz/2-hy) :
    2*(hy/2-dy) < hz/2-dz ∧ 2*(hy/2+dy) < hz/2+dz := by
  constructor <;> linarith [le_abs_self (dy-dz/2),neg_le_abs (dy-dz/2)]

/-- The only possible high sheet and its unwrapped transverse displacement. -/
theorem high_sheet {u e : ℝ} {k : ℤ} (hu : |u| < 1/8) (he : |e| < 3/8)
    (eqn : u-e=(k:ℝ)/2) : u=e := by
  have ur := abs_lt.mp hu
  have er := abs_lt.mp he
  have kr : (-1:ℝ) < (k:ℝ) ∧ (k:ℝ) < 1 := by constructor <;> linarith
  have ki : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast kr
  rw [show k=0 by omega, Int.cast_zero] at eqn
  linarith

/-- The natural transverse cutoff gives an additive height gap on the upper sheet. -/
theorem upper_wedge_growth {py pz qy qz γ η : ℝ} (geom : qy < py+γ)
    (rise : 2*py < pz) (sheet : γ+pz/2+η ≤ qz) : qy+η < qz := by linarith

/-- A low endpoint with small displacement cannot pair with a high endpoint
to produce an inserted midpoint. Transverse units here are the original ones. -/
theorem low_endpoint_cut {u w d s h t v : ℝ} (ht : h=s+t)
    (shift : (1:ℝ)/4 ≤ |u|+|w|+|d|) (high : 2*|w| < v*t)
    (cap : 2*|d| < v*(1-h)) : 1/4-v*(1-s)/2 < |u| := by
  rw [ht] at cap
  nlinarith

end Erdos142CurvedMarker

#print axioms Erdos142CurvedMarker.nonnegative_time_carry
#print axioms Erdos142CurvedMarker.negative_wrap_impossible
#print axioms Erdos142CurvedMarker.high_growth
#print axioms Erdos142CurvedMarker.high_sheet
#print axioms Erdos142CurvedMarker.upper_wedge_growth
#print axioms Erdos142CurvedMarker.low_endpoint_cut
