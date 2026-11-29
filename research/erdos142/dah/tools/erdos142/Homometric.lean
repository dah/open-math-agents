import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos142Homometric
open Finset

def freeDigits : Finset ℕ := {0,1,4,5,11,13}
def otherDigits : Finset ℕ := {0,1,2,6,10,13}
def differenceCount (s : Finset ℕ) (h : ℕ) : ℕ :=
  ((s ×ˢ s).filter (fun x => x.1+h=x.2)).card

set_option maxRecDepth 50000 in
theorem same_counts : ∀ h : Fin 14,
    differenceCount freeDigits h.val = differenceCount otherDigits h.val := by decide

set_option maxRecDepth 50000 in
theorem free_mod_19 : ∀ x ∈ freeDigits, ∀ y ∈ freeDigits, ∀ z ∈ freeDigits,
    (x+z)%19 = (2*y)%19 → x=y ∧ y=z := by decide

theorem other_has_triple : 0 ∈ otherDigits ∧ 1 ∈ otherDigits ∧ 2 ∈ otherDigits := by decide

/-- Switching the two second summands preserves the ordered difference.
The map (i,j,k,l) ↦ (i,l,k,j) is its own inverse. -/
theorem difference_switch (u v w t : ℤ) : (u+v)-(w+t)=(u-t)-(w-v) := by ring

end Erdos142Homometric

#print axioms Erdos142Homometric.same_counts
#print axioms Erdos142Homometric.free_mod_19
#print axioms Erdos142Homometric.other_has_triple
#print axioms Erdos142Homometric.difference_switch
