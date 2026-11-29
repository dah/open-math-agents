import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142PinnedFour

open Finset

/-- The reflected-pair estimate holds for weights throughout the unit interval. -/
theorem pair_estimate (a b c d : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    a + b - 1 + (1-a)*(1-b) - (1-c)*(1-d) ≤ a*b*c + a*b*d := by
  have hab0 := mul_nonneg ha.1 hb.1
  have hab1 : a*b ≤ 1 := (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)
  by_cases hs : c+d ≤ 1
  · have h := mul_nonneg (sub_nonneg.mpr hab1) (sub_nonneg.mpr hs)
    nlinarith [mul_nonneg hc.1 hd.1]
  · have h := mul_nonneg hab0 (sub_nonneg.mpr (le_of_not_ge hs))
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hd.2)]

/-- Inclusion-exclusion for three weights. -/
theorem triple_estimate (a b c : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) : a+b+c-2 ≤ a*b*c := by
  have hab : a*b ≤ 1 := (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
             mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc.2)]

/-- The pinned count, summed over a finite space of directions. For an odd
group use the nonzero directions and the permutations h ↦ -h and h ↦ 2h. -/
theorem pinned_count {ι : Type*} [Fintype ι] (n d : Equiv.Perm ι)
    (nn : ∀ i, n (n i) = i) (nd : ∀ i, d (n i) = n (d i))
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    let P := ∑ i, f i * f (n i) * f (d i)
    (2*(∑ i, f i) - Fintype.card ι ≤ 2*P) ∧
    (3*(∑ i, f i) - 2*Fintype.card ι ≤ P) := by
  let E := fun i => (1-f i)*(1-f (n i))
  let p := fun i => f i*f (n i)*f (d i)
  have pe (i : ι) : p (n i) = f i*f (n i)*f (n (d i)) := by
    simp only [p, nn, nd]
    ring
  have h₁ := Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    show f i + f (n i) - 1 + E i - E (d i) ≤ p i + p (n i) by
      rw [pe]
      exact pair_estimate _ _ _ _ (hf i) (hf (n i)) (hf (d i)) (hf (n (d i))))
  have h₂ := Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    triple_estimate _ _ _ (hf i) (hf (n i)) (hf (d i)))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp n f, Equiv.sum_comp d f,
    Equiv.sum_comp n p, Equiv.sum_comp d E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h₁ h₂
  dsimp only
  change _ ≤ 2*(∑ i, p i) ∧ _ ≤ ∑ i, p i
  change _ ≤ ∑ i, p i at h₂
  constructor <;> linarith

end Erdos142PinnedFour

#print axioms Erdos142PinnedFour.pinned_count
