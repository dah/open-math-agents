import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142Dilate

/-- The endpoint map is injective on a transversal when the endomorphism squares to zero. -/
theorem endpoint_injective {G : Type*} [AddCommGroup G] (D : G →+ G)
    (nilpotent : ∀ x, D (D x) = 0) (A : Set G) (inj : Set.InjOn D A)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (eq : D a - b = D c - d) : a = c ∧ b = d := by
  have image := congrArg D eq
  simp only [map_sub, nilpotent, zero_sub, neg_inj] at image
  have bd := inj hb hd image
  subst d
  exact ⟨inj ha hc (sub_left_inj.mp eq), rfl⟩

noncomputable def rise (base : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => max 0 (x - base) + rise x xs

private theorem rise_nonneg (base : ℝ) (xs : List ℝ) : 0 ≤ rise base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (le_max_left ..) (ih x)

private theorem level_le (base : ℝ) (xs : List ℝ) (y : ℝ) (hy : y ∈ xs) :
    y ≤ base + rise base xs := by
  induction xs generalizing base with
  | nil => simp at hy
  | cons x xs ih =>
    rw [rise]
    have step := le_max_right (0 : ℝ) (x-base)
    rcases List.mem_cons.mp hy with rfl | h
    · linarith [rise_nonneg y xs]
    · linarith [ih x h]

private theorem sum_le (xs : List ℝ) (M : ℝ) (h : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ (xs.length : ℝ) * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
    linarith

/-- A profile with a zero initial layer gains at least its average in the adjacent envelope. -/
theorem sum_le_length_mul_rise (xs : List ℝ) : xs.sum ≤ (xs.length : ℝ) * rise 0 xs :=
  sum_le xs _ (fun x hx => by simpa using level_le 0 xs x hx)

end Erdos142Dilate
