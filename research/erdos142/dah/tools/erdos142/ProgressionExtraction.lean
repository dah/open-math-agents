import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos142Extraction

/-- Caro–Tuza's contribution for one vertex of the given degree. -/
noncomputable def weight (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => weight k d * ((k-1)*(d+1)) / ((k-1)*(d+1)+1)

theorem weight_nonneg (k : ℝ) (hk : 2 ≤ k) (d : ℕ) : 0 ≤ weight k d := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    have h : 0 ≤ k-1 := by linarith
    simp only [weight]
    positivity

/-- After multiplication by the progression factor, the local contribution
is increasing with the degree. This identifies degree one as the sharp case. -/
theorem weighted_step (k : ℝ) (hk : 2 ≤ k) (d : ℕ) :
    (k+2*d)*weight k d ≤ (k+2*(d+1))*weight k (d+1) := by
  have hk' : 0 < k-1 := by linarith
  have den : 0 < (k-1)*(d+1)+1 := by positivity
  rw [weight, mul_div_assoc', le_div_iff₀ den]
  have surplus := mul_nonneg (sub_nonneg.mpr hk)
    (show 0 ≤ (2*(d:ℝ)+1) by positivity)
  nlinarith [mul_nonneg surplus (weight_nonneg k hk d)]

theorem degree_one_minimizes (k : ℝ) (hk : 2 ≤ k) (d : ℕ) (hd : 1 ≤ d) :
    (k+2)*(k-1)/k ≤ (k+2*d)*weight k d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have nz : k ≠ 0 := by linarith
    simp only [weight, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, one_mul]
    rw [show k-1+1=k by ring]
    field_simp
    ring_nf
    exact le_rfl
  | succ d hd ih =>
    simpa only [Nat.cast_succ] using ih.trans (weighted_step k hk d)

end Erdos142Extraction
