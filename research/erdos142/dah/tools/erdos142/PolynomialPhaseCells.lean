import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Erdos142PhaseCells

/-- The jth coarse cell of an ordinary representative of a cyclic progression
has the indicated affine label, up to an error from 0 through j. -/
theorem cell_carry {q p x h z a b s t wrap j : ℤ} (hp : 0 < p)
    (hj : 0 ≤ j) (hs : 0 ≤ s ∧ s < p) (ht : 0 ≤ t ∧ t < p)
    (start : q*x = p*a + s) (step : q*h = p*b + t)
    (repr : z = x + j*h - p*wrap) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ j ∧ (q*z)/p = a + j*b - q*wrap + e := by
  refine ⟨(s+j*t)/p, Int.ediv_nonneg (add_nonneg hs.1 (mul_nonneg hj ht.1)) hp.le, ?_, ?_⟩
  · have ht' := mul_le_mul_of_nonneg_left (le_of_lt ht.2) hj
    have bound : s+j*t < (j+1)*p := by linarith
    have upper := (Int.ediv_lt_iff_lt_mul hp).mpr bound
    omega
  · have eqn : q*z = (s+j*t) + (a+j*b-q*wrap)*p := by
      linear_combination q * repr + start + j * step
    rw [eqn, Int.add_mul_ediv_right _ _ hp.ne']
    exact add_comm _ _

/-- Once the errors and two distinct positions are fixed, their two cell
values determine the coarse start and step over any field. -/
theorem two_positions {K : Type*} [Field K] {i j a b c d : K} (hij : i ≠ j)
    (first : a+i*b = c+i*d) (second : a+j*b = c+j*d) :
    a = c ∧ b = d := by
  have det : (i-j)*(b-d) = 0 := by linear_combination first - second
  have bd := sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left (sub_ne_zero.mpr hij))
  rw [bd] at first
  exact ⟨add_right_cancel first, bd⟩

end Erdos142PhaseCells
