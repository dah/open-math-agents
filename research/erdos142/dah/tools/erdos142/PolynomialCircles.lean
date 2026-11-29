import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

namespace Erdos142PolynomialCircles

open Finset Polynomial

/-- A rational part with denominator q cannot change modulo one inside a fine cell
when both the real error and the cell diameter are small compared with 1/q. -/
theorem separate_rational_part (q n m : ℤ) (r e y : ℝ)
    (hqr : (q : ℝ) * r = n) (hy : r + e = m + y)
    (he : |(q : ℝ) * e| < 1/2) (hf : |(q : ℝ) * y| < 1/2)
    (hq : 0 < q) : r = m ∧ e = y := by
  have diff : ((n-q*m : ℤ) : ℝ) = (q : ℝ)*y-(q : ℝ)*e := by
    push_cast
    have h := congrArg (fun t : ℝ => (q : ℝ)*t) hy
    linarith only [hqr, mul_add (q:ℝ) r e, mul_add (q:ℝ) (m:ℝ) y, h]
  have small : (-1:ℝ) < ((n-q*m : ℤ):ℝ) ∧ ((n-q*m : ℤ):ℝ) < 1 := by
    rw [diff]
    constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2,
      (abs_lt.mp hf).1,(abs_lt.mp hf).2]
  have ismall : (-1:ℤ) < n-q*m ∧ n-q*m < 1 := by exact_mod_cast small
  have iz : n = q*m := by omega
  have Hz : (q:ℝ)*r=(q:ℝ)*(m:ℝ) := by rw [hqr,iz]; push_cast; rfl
  have hr : r = m := (mul_right_inj' (by exact_mod_cast (ne_of_gt hq))).mp Hz
  exact ⟨hr,by linarith⟩

/-- A real interval centered at a point outside the cut stays on one branch
of fractional part when its radius is smaller than the distance to the cut. -/
theorem common_floor {x y δ : ℝ}
    (hl : δ < Int.fract x) (hr : Int.fract x < 1-δ)
    (close : |y-x| < δ) : ⌊y⌋ = ⌊x⌋ := by
  apply Int.floor_eq_iff.mpr
  unfold Int.fract at hl hr
  constructor <;> linarith [(abs_lt.mp close).1,(abs_lt.mp close).2]

/-- The evaluation bound for either interpolation in the two-grid argument. -/
theorem interpolation_bound (s : Finset ℕ) (f : ℝ[X]) (v : ℕ → ℝ)
    (x ε A : ℝ) (nodes : Set.InjOn v s) (deg : f.degree < s.card)
    (εpos : 0 ≤ ε) (hvals : ∀ i ∈ s, |f.eval (v i)| ≤ ε)
    (weights : ∀ i ∈ s, |(Lagrange.basis s v i).eval x| ≤ A) :
    |f.eval x| ≤ s.card * (ε*A) := by
  calc
    |f.eval x| = |∑ i ∈ s, f.eval (v i) * (Lagrange.basis s v i).eval x| := by
      conv_lhs => rw [Lagrange.eq_interpolate nodes deg]
      simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
    _ ≤ ∑ i ∈ s, |f.eval (v i) * (Lagrange.basis s v i).eval x| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, ε*A := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hvals i hi) (weights i hi) (abs_nonneg _) εpos
    _ = _ := by simp

end Erdos142PolynomialCircles

#print axioms Erdos142PolynomialCircles.separate_rational_part
#print axioms Erdos142PolynomialCircles.common_floor
#print axioms Erdos142PolynomialCircles.interpolation_bound
