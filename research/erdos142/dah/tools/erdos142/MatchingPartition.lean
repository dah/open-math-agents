import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open Finset

namespace Erdos142Matching

/-- A product on a good collection is bounded by the polynomial over all good
subcollections. Apply to hereditary collections of pairwise disjoint edges. -/
theorem matching_expansion {E : Type*} [DecidableEq E] (edges m : Finset E)
    (good : Finset E → Prop) [DecidablePred good] (sub : m ⊆ edges)
    (hereditary : ∀ s ⊆ m, good s) (v : E → ℝ) (pos : ∀ e, 0 ≤ v e) :
    (∏ e ∈ m, (1 + v e)) ≤
      ∑ s ∈ edges.powerset.filter good, ∏ e ∈ s, v e := by
  rw [prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    have sm := mem_powerset.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (sm.trans sub), hereditary s sm⟩
  · intro s _ _
    exact prod_nonneg fun e _ => pos e

/-- Enlarging the matching sum after its expectations have factored gives an
ordinary product over the edges. -/
theorem matching_product_bound {E : Type*} [DecidableEq E] (edges : Finset E)
    (good : Finset E → Prop) [DecidablePred good]
    (v : E → ℝ) (pos : ∀ e, 0 ≤ v e) :
    (∑ s ∈ edges.powerset.filter good, ∏ e ∈ s, v e) ≤
      ∏ e ∈ edges, (1 + v e) := by
  rw [prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro s _ _
  exact prod_nonneg fun e _ => pos e

end Erdos142Matching
