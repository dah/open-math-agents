import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos142PrimeCycle

/-- A common residue tag on an unwrapped progression converts the chart step
into a representative of the final step. Here the common multiplier is j*c. -/
theorem tagged_step {q p j c h m e : ℤ} (hq : q ≠ 0)
    (coprime : IsCoprime q p) (label : j*q*h - p*m = e) (tag : q ∣ e) :
    ∃ v w : ℤ, e = q*v ∧ (j*c)*h - p*(c*w) = c*v := by
  obtain ⟨v, hv⟩ := tag
  have hpm : q ∣ p*m := ⟨j*h-v, by linear_combination -label - hv⟩
  obtain ⟨w, hw⟩ := coprime.dvd_of_dvd_mul_left hpm
  refine ⟨v, w, hv, ?_⟩
  rw [hw, hv] at label
  have step : q * (j*h - p*w - v) = 0 := by linear_combination label
  have small := (mul_eq_zero.mp step).resolve_left hq
  linear_combination c * small

/-- Two points outside the final gap lift an individual modular step exactly. -/
theorem outside_gap {p g x y e m : ℤ} (hx : g ≤ x) (hX : x < p)
    (hy : g ≤ y) (hY : y < p) (neg : -g ≤ e) (pos : e ≤ g)
    (step : y - x - e = p*m) : y - x = e := by
  have hp : 0 < p := by omega
  have hm : m = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with less | more
    · have hle : m ≤ -1 := by omega
      have bound := mul_le_mul_of_nonneg_left hle hp.le
      linarith
    · have hle : 1 ≤ m := by omega
      have bound := mul_le_mul_of_nonneg_left hle hp.le
      linarith
  rw [hm, mul_zero] at step
  linarith

/-- On a cycle of length u+v, a forward arc shorter than both halves has
an ordinary representative at the cut 0 or at the cut v. -/
theorem two_cuts {u v x span : ℤ} (h₁ : span < u)
    (h₂ : span < v) (hx : 0 ≤ x) (hX : x < u+v) :
    (0 ≤ x ∧ x+span < u+v) ∨
      (v ≤ x ∧ 0 ≤ x-v ∧ x-v+span < u+v) := by omega

end Erdos142PrimeCycle
