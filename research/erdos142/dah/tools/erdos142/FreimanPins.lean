import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace Erdos142FreimanPins

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The differences of a sum of j+1 points and a sum of j points. -/
def endpointSet (A : Set G) (j : ℕ) : Set G :=
  {x | ∃ t s : Multiset G, t.card = j + 1 ∧ s.card = j ∧
    (∀ a ∈ t, a ∈ A) ∧ (∀ a ∈ s, a ∈ A) ∧ x = t.sum - s.sum}

theorem mem_endpointSet {A : Set G} {a : G} (ha : a ∈ A) (j : ℕ) :
    a ∈ endpointSet A j := by
  let s := Multiset.replicate j a
  refine ⟨a ::ₘ s, s, by simp [s], by simp [s], ?_, ?_, by simp⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact (Multiset.eq_of_mem_replicate hx) ▸ ha
  · intro x hx
    exact (Multiset.eq_of_mem_replicate hx) ▸ ha

/-- Isolation of the possible endpoints reflects every balanced relation of the given order. -/
theorem freimanIso_of_endpoint_isolation (f : G →+ H) (A B : Set G) (j : ℕ)
    (sub : B ⊆ A)
    (good : ∀ a ∈ B, ∀ t ∈ endpointSet A j, f t = f a → t = a) :
    IsAddFreimanIso (j + 1) B (f '' B) f := by
  constructor
  · refine ⟨Set.mapsTo_image f B, ?_, ?_⟩
    · intro x hx y hy eq
      exact good y hy x (mem_endpointSet (sub hx) j) eq
    · intro y hy
      exact hy
  · intro s t hs ht cs ct
    have sn : s ≠ 0 := by intro h; simp [h] at cs
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero sn
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ha
    have card_rest : rest.card = j := by simpa using cs
    have target : t.sum - rest.sum ∈ endpointSet A j :=
      ⟨t, rest, ct, card_rest, fun x hx => sub (ht hx),
        fun x hx => sub (hs (Multiset.mem_cons_of_mem hx)), rfl⟩
    simp only [Multiset.map_cons, Multiset.sum_cons, ← map_multiset_sum]
    constructor
    · intro eq
      have image : f (t.sum - rest.sum) = f a := by
        rw [map_sub, ← eq, add_sub_cancel_right]
      have lifted := good a (hs (Multiset.mem_cons_self ..)) _ target image
      exact (sub_eq_iff_eq_add.mp lifted).symm
    · intro eq
      simpa using congrArg f eq

#print axioms freimanIso_of_endpoint_isolation

end Erdos142FreimanPins
