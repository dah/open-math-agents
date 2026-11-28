import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite mixed-radix products with independent row sets and an exceptional zero digit. -/
namespace Erdos142Zero
open Finset

def encode (m x r : ℕ) := m*x+r

def family (m : ℕ) (D : Finset ℕ) (H : ℕ → Finset ℕ) : Finset ℕ :=
  D.biUnion (fun d => (H d).image (fun x => encode m x d))

theorem mem_family {m x : ℕ} {D H} :
    x ∈ family m D H ↔ ∃ d ∈ D, ∃ h ∈ H d, encode m h d = x := by
  simp only [family, mem_biUnion, mem_image]

theorem digit {m x r : ℕ} (hr : r < m) : encode m x r % m = r := by
  rw [encode, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

theorem family_card {m : ℕ} (hm : 0 < m) (D : Finset ℕ) (H : ℕ → Finset ℕ)
    (small : ∀ d ∈ D, d < m) : (family m D H).card = ∑ d ∈ D, (H d).card := by
  unfold family
  rw [card_biUnion]
  · apply sum_congr rfl
    intro d _
    apply card_image_of_injective
    intro a b eq
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel eq)
  · intro i hi j hj hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, eq⟩ := mem_image.mp hy
    apply hne
    exact (digit (x := a) (small i hi)).symm.trans
      ((congrArg (· % m) eq.symm).trans (digit (small j hj)))

def DigitRule (m : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, (i+k)%m = (j+j)%m →
    (i=j ∧ k=j) ∨ (j=0 ∧ i≠0 ∧ k≠0 ∧ i+k=m)

def Strong (m : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, (i+k)%m = (j+j)%m → i=j ∧ k=j

theorem family_free {m : ℕ} (hm : 0 < m) (D : Finset ℕ) (H : ℕ → Finset ℕ)
    (small : ∀ d ∈ D, d < m) (digits : DigitRule m D)
    (rows : ∀ d ∈ D, ThreeAPFree (H d : Set ℕ))
    (mixed : ∀ i ∈ D, ∀ k ∈ D, i ≠ 0 → k ≠ 0 →
      ∀ a ∈ H i, ∀ b ∈ H 0, ∀ c ∈ H k, a+c+1 ≠ b+b) :
    ThreeAPFree (family m D H : Set ℕ) := by
  intro x hx y hy z hz he
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_family.mp hx
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_family.mp hy
  obtain ⟨k, hk, c, hc, rfl⟩ := mem_family.mp hz
  have eq := congrArg (· % m) he
  simp only [Nat.add_mod (encode _ _ _) (encode _ _ _) m, digit (small i hi),
    digit (small j hj), digit (small k hk)] at eq
  rcases digits _ hi _ hj _ hk eq with ⟨rfl,rfl⟩ | ⟨rfl,ni,nk,sum⟩
  · have eqh : m*(a+c) = m*(b+b) := by
      unfold encode at he
      rw [Nat.mul_add, Nat.mul_add]
      omega
    exact congrArg (fun t => encode m t _) (rows _ (by assumption) ha hb hc (Nat.eq_of_mul_eq_mul_left hm eqh))
  · have eqh : m*(a+c+1) = m*(b+b) := by
      unfold encode at he
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    exact False.elim (mixed i hi k hk ni nk a ha b hb c hc (Nat.eq_of_mul_eq_mul_left hm eqh))

theorem family_strong {m : ℕ} (hm : 0 < m) (D : Finset ℕ) (H : ℕ → Finset ℕ)
    (small : ∀ d ∈ D, d < m) (strong : Strong m D)
    (rows : ∀ d ∈ D, ThreeAPFree (H d : Set ℕ)) :
    ThreeAPFree (family m D H : Set ℕ) := by
  intro x hx y hy z hz he
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_family.mp hx
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_family.mp hy
  obtain ⟨k, hk, c, hc, rfl⟩ := mem_family.mp hz
  have eq := congrArg (· % m) he
  simp only [Nat.add_mod (encode _ _ _) (encode _ _ _) m, digit (small i hi),
    digit (small j hj), digit (small k hk)] at eq
  obtain ⟨rfl,rfl⟩ := strong _ hi _ hj _ hk eq
  have eqh : m*(a+c) = m*(b+b) := by
    unfold encode at he
    rw [Nat.mul_add, Nat.mul_add]
    omega
  exact congrArg (fun t => encode m t _) (rows _ (by assumption) ha hb hc (Nat.eq_of_mul_eq_mul_left hm eqh))

/-- The reflection test of @connoranderson (IntegerMask.lean) for this particular row set. -/
theorem reflected_free (A : List ℕ) (w mask mirror : ℕ)
    (small : A.all (fun x => decide (x ≤ w)) = true)
    (hit : A.all (fun x => mask.testBit x) = true)
    (rev : A.all (fun x => mirror.testBit (2*w-x)) = true)
    (check : A.all (fun b => decide (mask &&& (mirror >>> (2*w-b-b)) = 2^b)) = true) :
    ThreeAPFree (A.toFinset : Set ℕ) := by
  intro a ha b hb c hc eq
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hc' := List.mem_toFinset.mp hc
  have low {x : ℕ} (hx : x ∈ A) : x ≤ w := of_decide_eq_true (List.all_eq_true.mp small x hx)
  have bounds := And.intro (low ha') (And.intro (low hb') (low hc'))
  have right : mirror.testBit (2*w-b-b+a) = true := by
    simpa only [show 2*w-b-b+a = 2*w-c by omega] using List.all_eq_true.mp rev c hc'
  have both := congrArg (fun n : ℕ => n.testBit a) (of_decide_eq_true (List.all_eq_true.mp check b hb'))
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow,
    List.all_eq_true.mp hit a ha', right, Bool.and_self] at both
  exact (of_decide_eq_true both.symm).symm

end Erdos142Zero
