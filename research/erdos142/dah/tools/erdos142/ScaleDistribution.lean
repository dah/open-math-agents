import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

namespace Erdos142Scale

open Finset

private theorem radix_eq {b u v x y : ℕ} (hx : x < b) (hy : y < b)
    (he : b*u+x = b*v+y) : u = v ∧ x = y := by
  have hr := congrArg (fun z => z % b) he
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hr
  refine ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) ?_, hr⟩
  omega

/-- The lower digits occupy half of the radix, so neither side of a
midpoint equation carries into the upper digit. -/
theorem roth_product (n m : ℕ) :
    rothNumberNat n * rothNumberNat m ≤ rothNumberNat (2*m*n) := by
  obtain ⟨rows, hrows, rcard, rowFree⟩ := rothNumberNat_spec n
  obtain ⟨digits, hdigits, dcard, digitFree⟩ := rothNumberNat_spec m
  let b := 2*m
  let encode : ℕ × ℕ → ℕ := fun p => b*p.1+p.2
  have small {i} (h : i ∈ digits) : i < m := mem_range.mp (hdigits h)
  apply ThreeAPFree.le_rothNumberNat ((rows ×ˢ digits).image encode)
  · intro x hx y hy z hz he
    obtain ⟨⟨u,i⟩, hui, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨v,j⟩, hvj, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨w,k⟩, hwk, rfl⟩ := mem_image.mp hz
    obtain ⟨hu, hi⟩ := mem_product.mp hui
    obtain ⟨hv, hj⟩ := mem_product.mp hvj
    obtain ⟨hw, hk⟩ := mem_product.mp hwk
    have eqn : b*(u+w)+(i+k) = b*(v+v)+(j+j) := by
      dsimp [encode] at he
      simpa only [Nat.mul_add, add_assoc, add_left_comm, add_comm] using he
    obtain ⟨er, ed⟩ := radix_eq (b := b)
      (by have := small hi; have := small hk; dsimp [b]; omega)
      (by have := small hj; dsimp [b]; omega) eqn
    have eu : u = v := rowFree hu hv hw er
    have ei : i = j := digitFree hi hj hk ed
    dsimp [encode]
    rw [eu, ei]
  · intro x hx
    obtain ⟨⟨u,i⟩, hui, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hi⟩ := mem_product.mp hui
    have hu' := mem_range.mp (hrows hu)
    have hi' := small hi
    change b*u+i < b*n
    calc
      _ < b*(u+1) := by rw [Nat.mul_succ]; dsimp [b]; omega
      _ ≤ b*n := Nat.mul_le_mul_left b hu'
  · have inj : Set.InjOn encode ↑(rows ×ˢ digits) := by
      rintro ⟨u,i⟩ hui ⟨v,j⟩ hvj he
      have hi := small (mem_product.mp hui).2
      have hj := small (mem_product.mp hvj).2
      obtain ⟨rfl,rfl⟩ := radix_eq (b := b) (by dsimp [b]; omega)
        (by dsimp [b]; omega) he
      rfl
    rw [card_image_of_injOn inj, card_product, rcard, dcard]

/-- An additive increment is small compared with the whole whenever many
copies of that increment fit. The factor is another genuine Roth number. -/
theorem roth_increment {n h m : ℕ} (hfit : 2*m*h ≤ n) :
    (rothNumberNat (n+h) - rothNumberNat n) * rothNumberNat m ≤ rothNumberNat n := by
  have inc := rothNumberNat_add_le n h
  calc
    _ ≤ rothNumberNat h * rothNumberNat m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ rothNumberNat (2*m*h) := roth_product h m
    _ ≤ rothNumberNat n := rothNumberNat.mono hfit

/-- For cells with a common capacity, the probability of any union of cells
differs from its uniform cell fraction by at most the fraction of empty
capacity. The two natural-number inequalities express the absolute value
without subtraction or division on the left. -/
theorem cell_discrepancy {ι : Type*} [DecidableEq ι] (cells chosen : Finset ι)
    (hsub : chosen ⊆ cells) (weight : ι → ℕ) (cap : ℕ)
    (hcap : ∀ i ∈ cells, weight i ≤ cap) :
    let S := ∑ i ∈ cells, weight i
    let W := ∑ i ∈ chosen, weight i
    let J := cells.card
    let B := chosen.card
    cap*(J*W) ≤ cap*(S*B)+S*(J*cap-S) ∧
      cap*(S*B) ≤ cap*(J*W)+S*(J*cap-S) := by
  dsimp only
  let S := ∑ i ∈ cells, weight i
  let J := cells.card
  have bound (I : Finset ι) (hi : I ⊆ cells) :
      ∑ i ∈ I, weight i ≤ I.card * cap := by
    calc
      _ ≤ ∑ _i ∈ I, cap := sum_le_sum fun i h => hcap i (hi h)
      _ = _ := by simp
  have full : S ≤ J*cap := bound cells (by rfl)
  have upper (I : Finset ι) (hi : I ⊆ cells) :
      cap*(J*(∑ i ∈ I, weight i)) ≤ cap*(S*I.card)+S*(J*cap-S) := by
    let W := ∑ i ∈ I, weight i
    have hw : W ≤ S := sum_le_sum_of_subset_of_nonneg hi (by intros; omega)
    have total : S+(J*cap-S) = J*cap := Nat.add_sub_of_le full
    calc
      _ = (S+(J*cap-S))*W := by rw [total]; dsimp [W]; ring
      _ = S*W+(J*cap-S)*W := Nat.add_mul _ _ _
      _ ≤ S*(I.card*cap)+(J*cap-S)*S := Nat.add_le_add
        (Nat.mul_le_mul_left _ (bound I hi)) (Nat.mul_le_mul_left _ hw)
      _ = _ := by ring
  refine ⟨upper chosen hsub, ?_⟩
  have hc := upper (cells \ chosen) sdiff_subset
  have hs : (∑ i ∈ cells \ chosen, weight i)+(∑ i ∈ chosen, weight i) = S := sum_sdiff hsub
  have hj : (cells \ chosen).card+chosen.card = J := card_sdiff_add_card_eq_card hsub
  have ws := congrArg (fun s => cap*(J*s)) hs
  have bs := congrArg (fun t => cap*(S*t)) hj
  simp only [Nat.mul_add] at ws bs
  change cap*(S*chosen.card) ≤ cap*(J*(∑ i ∈ chosen, weight i))+S*(J*cap-S)
  rw [Nat.mul_comm S J] at bs
  omega

end Erdos142Scale
