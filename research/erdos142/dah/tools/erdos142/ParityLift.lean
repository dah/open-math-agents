import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic

namespace Erdos142Parity

variable {q : ℕ}

/-- The support selects the second coordinates. The coloring chooses their parities. -/
def graph (s : Set (ZMod q)) (c : ZMod q → ZMod 2) : Set (ZMod 2 × ZMod q) :=
  {p | p.2 ∈ s ∧ p.1 = c p.2}

/-- Endpoints of each nonconstant midpoint triple in the support have different colors. -/
def proper (s : Set (ZMod q)) (c : ZMod q → ZMod 2) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s →
    x + z = y + y → x ≠ z → c x ≠ c z

private theorem parity_sum : ∀ i j k : ZMod 2, i + k = j + j ↔ i = k := by decide

theorem fiber_unique {A : Set (ZMod 2 × ZMod q)} (h : ThreeAPFree A)
    {i j : ZMod 2} {x : ZMod q} (hi : (i, x) ∈ A) (hj : (j, x) ∈ A) : i = j :=
  congrArg Prod.fst (h hi hj hi (Prod.ext ((parity_sum i j i).2 rfl) rfl))

theorem graph_free_iff (hq : Odd q) (s : Set (ZMod q)) (c : ZMod q → ZMod 2) :
    ThreeAPFree (graph s c) ↔ proper s c := by
  constructor
  · intro h x hx y hy z hz he hne hc
    have hxy : x = y := congrArg Prod.snd
      (h (a := (c x, x)) ⟨hx, rfl⟩ (b := (c y, y)) ⟨hy, rfl⟩
        (c := (c z, z)) ⟨hz, rfl⟩ (Prod.ext ((parity_sum _ _ _).2 hc) he))
    subst y
    exact hne (add_left_cancel he).symm
  · rintro h ⟨i,x⟩ hx ⟨j,y⟩ hy ⟨k,z⟩ hz he
    change x ∈ s ∧ i = c x at hx
    change y ∈ s ∧ j = c y at hy
    change z ∈ s ∧ k = c z at hz
    obtain ⟨hx, rfl⟩ := hx
    obtain ⟨hy, rfl⟩ := hy
    obtain ⟨hz, rfl⟩ := hz
    have e : x + z = y + y := congrArg Prod.snd he
    have hc : c x = c z := (parity_sum _ _ _).1 (congrArg Prod.fst he)
    have hxz : x = z := by
      by_contra hne
      exact h hx hy hz e hne hc
    subst z
    have hzero : (x-y) + (x-y) = 0 := by rw [sub_add_sub_comm, e, sub_self]
    have hxy := sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hq).1 hzero)
    cases hxy
    rfl

theorem support_lift_iff (hq : Odd q) (s : Set (ZMod q)) :
    (∃ A : Set (ZMod 2 × ZMod q), ThreeAPFree A ∧ Prod.snd '' A = s) ↔ ∃ c, proper s c := by
  classical
  constructor
  · rintro ⟨A, hf, rfl⟩
    let c : ZMod q → ZMod 2 := fun x => if (0,x) ∈ A then 0 else 1
    have hg : graph (Prod.snd '' A) c = A := by
      ext ⟨i,x⟩
      change (x ∈ Prod.snd '' A ∧ i = c x) ↔ (i,x) ∈ A
      have choice {j : ZMod 2} (hj : (j,x) ∈ A) : j = c x := by
        dsimp [c]
        split_ifs with h0
        · exact fiber_unique hf hj h0
        · have hn : j ≠ 0 := fun e => h0 (e ▸ hj)
          exact (show ∀ j : ZMod 2, j ≠ 0 → j = 1 by decide) j hn
      constructor
      · rintro ⟨⟨⟨j,y⟩, hj, hy⟩, hi⟩
        change y = x at hy
        subst y
        have e := hi.trans (choice hj).symm
        exact e ▸ hj
      · intro hi
        exact ⟨⟨(i,x), hi, rfl⟩, choice hi⟩
    exact ⟨c, (graph_free_iff hq _ c).1 (by rw [hg]; exact hf)⟩
  · rintro ⟨c, hc⟩
    refine ⟨graph s c, (graph_free_iff hq s c).2 hc, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨i,y⟩, hy, rfl⟩
      exact hy.1
    · intro hx
      exact ⟨(c x,x), ⟨hx,rfl⟩, rfl⟩

theorem cyclic_free_iff (hq : Odd q) (s : Set (ZMod q)) (c : ZMod q → ZMod 2) :
    ThreeAPFree (ZMod.chineseRemainder hq.coprime_two_left ⁻¹' graph s c) ↔ proper s c := by
  let e := ZMod.chineseRemainder hq.coprime_two_left
  change ThreeAPFree (e ⁻¹' graph s c) ↔ proper s c
  rw [← graph_free_iff hq]
  constructor
  · intro h a ha b hb d hd eq
    have liftMem (p : ZMod 2 × ZMod q) (hp : p ∈ graph s c) : e.symm p ∈ e ⁻¹' graph s c := by
      change e (e.symm p) ∈ graph s c
      simpa using hp
    apply e.symm.injective
    exact h (liftMem a ha) (liftMem b hb) (liftMem d hd) (by simpa using congrArg e.symm eq)
  · intro h a ha b hb d hd eq
    apply e.injective
    exact h ha hb hd (by simpa using congrArg e eq)

end Erdos142Parity
