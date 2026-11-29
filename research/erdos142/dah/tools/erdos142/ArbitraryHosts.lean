import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142Hosts

/-- A modular midpoint in the narrow label cells is an ordinary midpoint. -/
theorem cell_labels {n a b c i : ℤ} {x y z : ℝ}
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n)
    (hx : |x| < 1/4) (hy : |y| < 1/4) (hz : |z| < 1/4)
    (eq : ((a:ℝ)+x)+((c:ℝ)+z)-2*((b:ℝ)+y) = 2*(n:ℝ)*(i:ℝ)) : a+c=2*b := by
  have ax := abs_lt.mp hx
  have ay := abs_lt.mp hy
  have az := abs_lt.mp hz
  have residual : (-1:ℝ) < ((a+c-2*b-2*n*i:ℤ):ℝ) ∧
      ((a+c-2*b-2*n*i:ℤ):ℝ) < 1 := by
    push_cast
    constructor <;> linarith [ax.1,ax.2,ay.1,ay.2,az.1,az.2]
  have ir : (-1:ℤ) < a+c-2*b-2*n*i ∧ a+c-2*b-2*n*i < 1 := by exact_mod_cast residual
  have ed : a+c-2*b=2*n*i := by omega
  have mag : |a+c-2*b| < 2*n := by rw [abs_lt]; omega
  have div : 2*n ∣ |a+c-2*b| := by
    by_cases h : 0 ≤ a+c-2*b
    · rw [abs_of_nonneg h,ed]; exact dvd_mul_right _ _
    · rw [abs_of_neg (lt_of_not_ge h),ed]; exact ⟨-i,(mul_neg _ _).symm⟩
  have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) mag div
  have ez := abs_eq_zero.mp zero
  omega

/-- Subtracting the two ordinary lift coordinates preserves the midpoint
law in the resulting integer labels. -/
theorem compression_midpoint {m shift x y z p q r : ℝ} {i j k : ℤ}
    (h : x+z=2*y) (g : p+r=2*q)
    (hx : (i:ℝ)=m*x-p+shift) (hy : (j:ℝ)=m*y-q+shift) (hz : (k:ℝ)=m*z-r+shift) :
    i+k=2*j := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [hx,hy,hz]
  nlinarith only [congrArg (fun a : ℝ => m*a) h, g]

end Erdos142Hosts

#print axioms Erdos142Hosts.cell_labels
#print axioms Erdos142Hosts.compression_midpoint
