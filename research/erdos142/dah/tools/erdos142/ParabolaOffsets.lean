import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos142Parabola

variable {F : Type*} [Field F]

/-- A midpoint on the parabola in a field of odd characteristic is constant. -/
theorem parabola_free (odd : (2 : F) ≠ 0) {x y z : F}
    (h₁ : x+z=2*y) (h₂ : x^2+z^2=2*y^2) : x=y ∧ z=y := by
  have h : 2*(x-y)^2=0 := by
    linear_combination h₂ + (x-z-2*y)*h₁
  have d := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
    ((mul_eq_zero.mp h).resolve_left odd))
  exact ⟨d, by linear_combination h₁ - d⟩

/-- The middle row for parameter u and offset (s,t), when s is nonzero. -/
def middle (s t u : F) := (t-u^2-(s-u)^2)/(2*s)

private theorem middle_identity (odd : (2 : F) ≠ 0) {s : F} (hs : s ≠ 0)
    (t u : F) : middle s t u * (2*s)=t-u^2-(s-u)^2 :=
  div_mul_cancel₀ _ (mul_ne_zero odd hs)

theorem prescribed_offset (odd : (2 : F) ≠ 0) {s : F} (hs : s ≠ 0) (t u : F) :
    let b := middle s t u
    (b+u)+(b+s-u)-2*b=s ∧ (b+u)^2+(b+s-u)^2-2*b^2=t := by
  dsimp only
  exact ⟨by ring, by linear_combination middle_identity odd hs t u⟩

/-- The three roles are obtained by taking (a,c)=(0,0), (1,0), (-1,s).
Each of these maps has fibres of size at most two. -/
theorem role_fibre_le_two [DecidableEq F] (odd : (2 : F) ≠ 0)
    {s : F} (hs : s ≠ 0) (t a c w : F) (T : Finset F) :
    (T.filter fun u => middle s t u + a*u+c=w).card ≤ 2 := by
  classical
  let U := T.filter (fun u => middle s t u+a*u+c=w)
  change U.card ≤ 2
  by_cases empty : U.Nonempty
  · obtain ⟨v,hv⟩ := empty
    have sub : U ⊆ {v,s*(1+a)-v} := by
      intro u hu
      have same := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      have prod : 2*((u-v)*(u+v-s*(1+a)))=0 := by
        linear_combination middle_identity odd hs t u - middle_identity odd hs t v - (2*s)*same
      rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left odd) with h | h
      · simp [sub_eq_zero.mp h]
      · have h' : u=s*(1+a)-v := by linear_combination h
        simp [h']
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

end Erdos142Parabola
