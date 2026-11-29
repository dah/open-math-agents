import RefAll
import ZeroFiberWitness

/-! Combine the finite witness with @connoranderson's punctured all-size theorem.
The one-based translation and extremal-set conversion follow RefAll.lean. -/
namespace Erdos142Zero
open Erdos142Nroot Finset
set_option exponentiation.threshold 1000
set_option maxRecDepth 10000

theorem all_sizes (n : ℕ) (hn : 1 ≤ n) : Erdos142Graded.Bound n := by
  by_cases good : Erdos142Graded.Good n
  · exact Erdos142Graded.all_sizes n hn good
  · unfold Erdos142Graded.Good at good
    have lo : 555337 ≤ n := by omega
    have hi : n ≤ 556564 := by omega
    exact ⟨400379100, pack_shrink finite_witness hi,
      gap_power.trans (Nat.pow_le_pow_left lo 599)⟩

theorem one_based (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ x ∈ S, 1 ≤ x ∧ x^400 ≤ n^599) ∧ ThreeAPFree (S : Set ℕ) := by
  obtain ⟨w, ⟨S,hcard,hspan,hfree⟩,hpower⟩ := all_sizes n hn
  let up : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  refine ⟨S.map up, by simpa using hcard, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact ⟨Nat.succ_pos _, (Nat.pow_le_pow_left (Nat.succ_le_succ (hspan a ha)) 400).trans hpower⟩
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hz
    change (a+1)+(c+1)=(b+1)+(b+1) at eq
    exact congrArg up (hfree ha hb hc (by omega))

theorem uniform_erdos142 {n N k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (size : n^599 ≤ N^400) :
    n ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A, hc, hw, hf⟩ := one_based n hn
  have sub : A ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hw x hx
    exact mem_Icc.mpr ⟨hlo, (Nat.pow_le_pow_iff_left (by decide : 400 ≠ 0)).mp (hhi.trans size)⟩
  unfold Set.IsAPOfLengthFree.maxCard
  rw [← hc]
  refine le_csSup ?_ ⟨A,sub,progression_free_from_three hf hk,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨B, hB, _, rfl⟩
  exact card_le_card hB

end Erdos142Zero
#print axioms Erdos142Zero.all_sizes
#print axioms Erdos142Zero.one_based
#print axioms Erdos142Zero.uniform_erdos142
