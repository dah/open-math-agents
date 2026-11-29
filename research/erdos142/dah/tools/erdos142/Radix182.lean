import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Prod

namespace Erdos142Radix

open Finset

/-- Gavin Theobald's 2004 alphabet, also obtained from team note 181852 by x ↦ 33x+158. -/
def digits : Finset ℕ :=
  {0, 5, 6, 9, 22, 23, 29, 31, 32, 34, 43, 48, 50, 51,
   60, 61, 75, 84, 85, 92, 101, 103, 104, 106, 112, 129, 130, 135}

theorem digit_count : digits.card = 28 := by decide

theorem digit_bound : ∀ x ∈ digits, x < 136 := by decide

set_option maxRecDepth 100000 in
theorem digit_midpoints : ∀ i ∈ digits, ∀ j ∈ digits, ∀ k ∈ digits,
    (i + k) % 182 = (j + j) % 182 → i = j ∧ k = j := by decide

/-- Place one copy of the alphabet at the start of each row of an extremal set. -/
theorem pack (n : ℕ) :
    28 * rothNumberNat n ≤ rothNumberNat (182 * (n - 1) + 136) := by
  obtain ⟨rows, hrows, hcard, hfree⟩ := rothNumberNat_spec n
  let encode : ℕ × ℕ → ℕ := fun p => 182 * p.1 + p.2
  apply ThreeAPFree.le_rothNumberNat ((rows ×ˢ digits).image encode)
  · intro x hx y hy z hz heq
    obtain ⟨⟨u,i⟩, hui, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨v,j⟩, hvj, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨w,k⟩, hwk, rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hi⟩ := mem_product.mp hui
    obtain ⟨hv,hj⟩ := mem_product.mp hvj
    obtain ⟨hw,hk⟩ := mem_product.mp hwk
    dsimp [encode] at heq ⊢
    have hmod : (i+k) % 182 = (j+j) % 182 := by omega
    obtain ⟨rfl, rfl⟩ := digit_midpoints i hi j hj k hk hmod
    have hrow := hfree hu hv hw (show u+w = v+v by omega)
    omega
  · intro x hx
    obtain ⟨⟨r,d⟩, hrd, rfl⟩ := mem_image.mp hx
    have hr := mem_range.mp (hrows (mem_product.mp hrd).1)
    have hd := digit_bound d (mem_product.mp hrd).2
    dsimp [encode]
    omega
  · have inj : Set.InjOn encode ↑(rows ×ˢ digits) := by
      rintro ⟨u,i⟩ hui ⟨v,j⟩ hvj heq
      have hi := digit_bound i (mem_product.mp hui).2
      have hj := digit_bound j (mem_product.mp hvj).2
      dsimp [encode] at heq
      apply Prod.ext <;> dsimp <;> omega
    rw [card_image_of_injOn inj, card_product, hcard, digit_count, Nat.mul_comm]

end Erdos142Radix
