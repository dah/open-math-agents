import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

namespace Erdos142PrimeLifts

/-- Two points above the same simple root modulo p which agree in their
polynomial values modulo p^a already agree modulo p^a. -/
theorem simple_root_lift (f : Polynomial ℤ) {p x t : ℤ} (a : ℕ)
    (hp : Prime p) (ht : p ∣ t) (unit : ¬ p ∣ f.derivative.eval x)
    (collision : p^a ∣ f.eval (x+t) - f.eval x) : p^a ∣ t := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x t
  have hct : p ∣ c*t := dvd_mul_of_dvd_right ht c
  have hcop : IsCoprime p (c*t+f.derivative.eval x) := by
    apply hp.coprime_iff_not_dvd.mpr
    exact fun h => unit ((dvd_add_right hct).mp h)
  apply hcop.pow_left.dvd_of_dvd_mul_left
  have heq : (c*t+f.derivative.eval x)*t = f.eval (x+t)-f.eval x := by
    rw [← hc]
    ring
  rw [heq]
  exact collision

/-- Two independent residue root lists control the number of integer
representatives up to the product of their moduli. -/
theorem two_residue_lists (indices roots₁ roots₂ : Finset ℕ) {p q : ℕ}
    (cop : p.Coprime q) (short : ∀ i ∈ indices, i < p*q)
    (first : ∀ i ∈ indices, i%p ∈ roots₁)
    (second : ∀ i ∈ indices, i%q ∈ roots₂) :
    indices.card ≤ roots₁.card * roots₂.card := by
  let f (i : ℕ) := (i%p, i%q)
  have h : indices.card ≤ (roots₁ ×ˢ roots₂).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_product.mpr ⟨first i hi, second i hi⟩
    · intro i hi j hj equality
      have h₁ : i ≡ j [MOD p] := congrArg Prod.fst equality
      have h₂ : i ≡ j [MOD q] := congrArg Prod.snd equality
      exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
        (short i hi) (short j hj)
  simpa using h

end Erdos142PrimeLifts

#print axioms Erdos142PrimeLifts.simple_root_lift
#print axioms Erdos142PrimeLifts.two_residue_lists
