import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Erdos142Counting

open Finset

/-- Removing one representative of every cover edge internal to a cell
leaves a set avoiding all forbidden configurations in that cell. -/
theorem cell_deletion {α : Type*} [DecidableEq α]
    (vertices : Finset α) (edges cover : Finset (Finset α)) (capacity : ℕ)
    (cap : ∀ A ⊆ vertices, (∀ f ∈ edges, ¬ f ⊆ A) → A.card ≤ capacity)
    (covered : ∀ f ∈ edges, f ⊆ vertices → ∃ e ∈ cover, e ⊆ f)
    (inhabited_edges : ∀ e ∈ cover, e.Nonempty) :
    vertices.card ≤ capacity + (cover.filter (· ⊆ vertices)).card := by
  classical
  let localEdges := cover.filter (· ⊆ vertices)
  have inside (e : {e // e ∈ localEdges}) : e.val.Nonempty :=
    inhabited_edges e.val (mem_filter.mp e.property).1
  let rep (e : {e // e ∈ localEdges}) : α := Classical.choose (inside e)
  let removed := localEdges.attach.image rep
  have hit (e : {e // e ∈ localEdges}) : rep e ∈ removed :=
    mem_image.mpr ⟨e, mem_attach _ _, rfl⟩
  have small := cap (vertices \ removed) sdiff_subset (by
    intro f hf hs
    obtain ⟨e,he,hef⟩ := covered f hf (hs.trans sdiff_subset)
    let ell : {e // e ∈ localEdges} := ⟨e,mem_filter.mpr ⟨he,hef.trans (hs.trans sdiff_subset)⟩⟩
    have chosen : rep ell ∈ e := Classical.choose_spec (inside ell)
    exact (mem_sdiff.mp (hs (hef chosen))).2 (hit ell))
  have few : removed.card ≤ localEdges.card := by
    simpa only [removed,card_attach] using (card_image_le (s := localEdges.attach) (f := rep))
  exact (card_le_card_sdiff_add_card (s := vertices) (t := removed)).trans (Nat.add_le_add small few)

/-- Double count the local cover edges for a family of partitions. -/
theorem average_cover {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hit : ι → κ → Prop) [DecidableRel hit] (size capacity repeats : ℕ)
    (local_bound : ∀ i, size ≤ capacity + (univ.filter (hit i)).card)
    (frequency : ∀ e, (univ.filter (fun i => hit i e)).card ≤ repeats) :
    Fintype.card ι * size ≤ Fintype.card ι * capacity + Fintype.card κ * repeats := by
  have swap : (∑ i, (univ.filter (hit i)).card) =
      ∑ e, (univ.filter (fun i => hit i e)).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  calc
    _ = ∑ _ : ι, size := by simp
    _ ≤ ∑ i, (capacity + (univ.filter (hit i)).card) := by
      exact sum_le_sum fun i _ => local_bound i
    _ = Fintype.card ι * capacity + ∑ e, (univ.filter (fun i => hit i e)).card := by
      rw [sum_add_distrib, swap]; simp
    _ ≤ Fintype.card ι * capacity + ∑ _ : κ, repeats := by
      exact Nat.add_le_add_left (sum_le_sum fun e _ => frequency e) _
    _ = _ := by simp

/-- Each increment of a nonnegative loss sequence is charged by at most
`width` translated windows, including when the windows overlap. -/
theorem window_budget (loss : ℕ → ℝ) (positive : ∀ i, 0 ≤ loss i) (count width : ℕ) :
    (∑ j ∈ range count, ∑ s ∈ range width, loss (j+s)) ≤
      width * ∑ i ∈ range (count+width), loss i := by
  rw [sum_comm]
  have one (s : ℕ) (hs : s ∈ range width) :
      (∑ j ∈ range count, loss (j+s)) ≤ ∑ i ∈ range (count+width), loss i := by
    let emb : ℕ ↪ ℕ := ⟨fun j => j+s, fun _ _ h => Nat.add_right_cancel h⟩
    have sub : (range count).map emb ⊆ range (count+width) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_range.mpr (Nat.add_lt_add (mem_range.mp hj) (mem_range.mp hs))
    have b := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => positive i)
    rw [sum_map] at b
    exact b
  calc
    _ ≤ ∑ _s ∈ range width, ∑ i ∈ range (count+width), loss i :=
      sum_le_sum fun s hs => one s hs
    _ = _ := by simp

end Erdos142Counting

#print axioms Erdos142Counting.cell_deletion
#print axioms Erdos142Counting.average_cover
#print axioms Erdos142Counting.window_budget
