import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Erdos142Fourfold

open Finset

private theorem overlap_bound {G : Type*} [Fintype G] [DecidableEq G]
    (a b k : Finset G) (h : a ∩ b ⊆ k) :
    a.card + b.card ≤ Fintype.card G + k.card := by
  have hu := (a ∪ b).card_le_univ
  have hi := card_le_card h
  have he := card_union_add_card_inter a b
  omega

/-- An element of order four bounds the size of a strongly 3AP-free subset. -/
theorem fourfold {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (t h : G) (ht : t+t=h) (hn : h≠0) (hh : h+h=0)
    (A : Finset G) (hf : ThreeAPFree (A : Set G)) : 4*A.card ≤ Fintype.card G + 4 := by
  have both (u v : G) : (u+h)+(v+h)=u+v := by rw [add_add_add_comm, hh, add_zero]
  let shift := fun u : G => u+h
  let D := A ∪ A.image shift
  have dis : Disjoint A (A.image shift) := by
    apply disjoint_left.mpr
    intro x hx hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    have e := hf hx hu hx (both u u)
    exact hn (add_left_cancel (show u+h = u+0 by simpa [shift] using e))
  have size : D.card = 2*A.card := by
    dsimp [D]
    rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ e => add_right_cancel e),
      two_mul]
  have member {x : G} (hx : x ∈ D) : ∃ u ∈ A, x=u ∨ x=u+h := by
    rcases mem_union.mp hx with hu | hi
    · exact ⟨x, hu, Or.inl rfl⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
      exact ⟨u, hu, Or.inr rfl⟩
  by_cases pair : ∃ a ∈ A, ∃ b ∈ A, b+b=a+a+h
  · obtain ⟨a, ha, b, hb, hpair⟩ := pair
    let P : Finset G := {a,b}
    let K := P ∪ P.image shift
    have small : K.card ≤ 4 := by
      have h1 : P.card ≤ 2 := (card_insert_le a {b}).trans_eq (by simp)
      have h2 := card_union_le P (P.image shift)
      have h3 : (P.image shift).card ≤ P.card := card_image_le
      dsimp [K]
      omega
    have single {w : G} (e : w+h=a+a) : w=b+b := by
      rw [hpair, ←e, add_assoc, hh, add_zero]
    have cover : D ∩ D.image (fun z => a+a-z) ⊆ K := by
      intro x hx
      obtain ⟨hx, hi⟩ := mem_inter.mp hx
      obtain ⟨z, hz, he⟩ := mem_image.mp hi
      have sum : x+z=a+a := by rw [←he, sub_add_cancel]
      obtain ⟨u, hu, eu⟩ := member hx
      obtain ⟨v, hv, ev⟩ := member hz
      have e : u+v=a+a ∨ u+v=b+b := by
        rcases eu with ex|ex <;> rcases ev with ez|ez
        · exact Or.inl (by simpa only [ex,ez] using sum)
        · exact Or.inr (single (by simpa only [ex,ez,←add_assoc] using sum))
        · exact Or.inr (single (by simpa only [ex,ez,add_right_comm u h v] using sum))
        · exact Or.inl (by simpa only [ex,ez,both] using sum)
      have hp : u ∈ P := by
        rcases e with e | e
        · simp [P, hf hu ha hv e]
        · simp [P, hf hu hb hv e]
      rcases eu with rfl | rfl
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_image_of_mem shift hp)
    have count := overlap_bound _ _ _ cover
    rw [card_image_of_injective _ (fun _ _ e => by simpa using e), size] at count
    omega
  · have doubled {x : G} (hx : x ∈ D) : ∃ a ∈ A, x+x=a+a := by
      obtain ⟨a, ha, e⟩ := member hx
      refine ⟨a, ha, ?_⟩
      rcases e with e | e
      · rw [e]
      · simpa only [e] using both a a
    have apart : Disjoint D (D.image (fun z => z+t)) := by
      apply disjoint_left.mpr
      intro x hx hi
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
      obtain ⟨a, ha, ea⟩ := doubled hz
      obtain ⟨b, hb, eb⟩ := doubled hx
      apply pair
      exact ⟨a, ha, b, hb, by rw [←eb, add_add_add_comm, ht, ea]⟩
    have count := (D ∪ D.image (fun z => z+t)).card_le_univ
    rw [card_union_of_disjoint apart, card_image_of_injective _ (fun _ _ e => add_right_cancel e),
      size] at count
    omega

theorem cyclic_bound (m : ℕ) (hm : 0 < m) (A : Finset (ZMod (4*m)))
    (hf : ThreeAPFree (A : Set (ZMod (4*m)))) : A.card ≤ m+1 := by
  let _ : NeZero (4*m) := ⟨by omega⟩
  have hn : (m : ZMod (4*m))+m ≠ 0 := by
    intro he
    rw [← Nat.cast_add] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hh : ((m : ZMod (4*m))+m)+(m+m)=0 := calc
    _ = ((4*m : ℕ) : ZMod (4*m)) := by push_cast; ring
    _ = 0 := ZMod.natCast_self _
  have count := fourfold (m : ZMod (4*m)) (m+m) rfl hn hh A hf
  rw [ZMod.card] at count
  omega

end Erdos142Fourfold
