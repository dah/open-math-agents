import Mathlib.Data.Finset.Prod

namespace Erdos142At54

open Finset

/-- The unique maximizer listed by the finite enumeration, indexed from zero. -/
def points : Finset ℕ :=
  {0, 1, 2, 4, 5, 7, 8, 9, 14, 17, 22, 23, 24, 26,
   27, 29, 30, 31, 36, 39, 44, 45, 46, 48, 49, 51, 52, 53}

def increasingTriples (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ 2*p.2-p.1 ∈ s

theorem size : points.card = 28 := by decide

theorem interval : ∀ x ∈ points, x < 54 := by decide

set_option maxRecDepth 100000 in
theorem triple_count : (increasingTriples points).card = 88 := by decide

private theorem no_extension : ∀ x ∈ points, ∀ y ∈ points, x < y →
    2*y-x ∈ points → 3*y-2*x ∉ points := by decide

theorem four_free (x d : ℕ) (hd : 0 < d) (h₀ : x ∈ points) (h₁ : x+d ∈ points)
    (h₂ : x+2*d ∈ points) : x+3*d ∉ points := by
  have e₂ : 2*(x+d)-x = x+2*d := by omega
  have e₃ : 3*(x+d)-2*x = x+3*d := by omega
  simpa only [e₃] using no_extension x h₀ (x+d) h₁ (by omega) (e₂.symm ▸ h₂)

end Erdos142At54
