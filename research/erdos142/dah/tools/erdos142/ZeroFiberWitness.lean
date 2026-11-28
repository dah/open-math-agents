import ZeroFiberData

namespace Erdos142Zero
open Finset Data

def regular : Finset ℕ := family 397 middle.toFinset (fun _ => inner.toFinset)
def exceptional : Finset ℕ := family 397 residues.toFinset (fun r => (group (whichGroup r)).toFinset)
def outerRows (r : ℕ) : Finset ℕ := if r = 0 then exceptional else regular
def witness : Finset ℕ := family 275 (insert 0 outer.toFinset) outerRows

theorem regular_free : ThreeAPFree (regular : Set ℕ) :=
  family_strong (by decide : 0 < 397) _ _ middle_bound middle_strong (fun _ _ => inner_free)

theorem exceptional_free : ThreeAPFree (exceptional : Set ℕ) :=
  family_strong (by decide : 0 < 397) _ _ residues_bound residues_strong (fun r _ => group_free (whichGroup r))

private theorem carry_cases (u v r a c t : ℕ) (hu : u < 397) (hv : v < 397) (hr : r < 397)
    (eq : 397*a+u+(397*c+v)+1 = 397*t+r+(397*t+r)) :
    (u+v+398 = 2*r ∧ a+c+1 = 2*t+2) ∨
    (u+v+398 = 2*r+397 ∧ a+c+1 = 2*t+1) ∨
    (u+v+398 = 2*r+794 ∧ a+c+1 = 2*t) := by omega

theorem mixed_excluded {x y z : ℕ} (hx : x ∈ regular) (hy : y ∈ exceptional) (hz : z ∈ regular) :
    x + z + 1 ≠ y + y := by
  obtain ⟨u, hu, a, ha, rfl⟩ := mem_family.mp hx
  obtain ⟨r, hr, t, ht, rfl⟩ := mem_family.mp hy
  obtain ⟨v, hv, c, hc, rfl⟩ := mem_family.mp hz
  intro eq
  unfold encode at eq
  have bu := middle_bound u hu
  have bv := middle_bound v hv
  have br := residues_bound r hr
  have low := sum_middle hu hv
  have high := sum_inner ha hc
  have ok := admissible hr ht
  unfold eligible at ok
  have choices := carry_cases u v r a c t bu bv br eq
  rcases choices with ⟨s,l⟩ | ⟨s,l⟩ | ⟨s,l⟩ <;>
    rw [s] at low <;> rw [l] at high <;> simp [low,high] at ok

theorem witness_free : ThreeAPFree (witness : Set ℕ) := by
  apply family_free (by decide : 0 < 275) _ _ outer_bound outer_rule
  · intro d _
    unfold outerRows
    split
    · exact exceptional_free
    · exact regular_free
  · intro i _ k _ ni nk a ha b hb c hc
    simp only [outerRows, if_neg ni, if_neg nk] at ha hb hc
    exact mixed_excluded ha hb hc

theorem regular_card : regular.card = 13800 := by
  rw [regular, family_card (by decide) _ _ middle_bound]
  simp [inner_card, middle_card]

theorem exceptional_card : exceptional.card = 4564 := by
  rw [exceptional, family_card (by decide) _ _ residues_bound]
  exact extra_card

private theorem zero_card {m : ℕ} (hm : 0 < m) (D H Z : Finset ℕ)
    (small : ∀ r ∈ insert 0 D, r < m) (nz : 0 ∉ D) :
    (family m (insert 0 D) (fun r => if r = 0 then Z else H)).card =
      Z.card + D.card * H.card := by
  rw [family_card hm _ _ small, sum_insert nz]
  have total : (∑ r ∈ D, (if r = 0 then Z else H).card) = ∑ _r ∈ D, H.card := by
    apply Finset.sum_congr rfl
    intro r hr
    have ne : r ≠ 0 := by rintro rfl; exact nz hr
    rw [if_neg ne]
  rw [total]
  simp

theorem witness_card : witness.card = 556564 := by
  calc
    witness.card = exceptional.card + outer.toFinset.card * regular.card :=
      zero_card (by decide : 0 < 275) outer.toFinset regular exceptional outer_bound outer_positive
    _ = 4564 + 40 * 13800 :=
      congrArg₂ (· + ·) exceptional_card (congrArg₂ (· * ·) outer_card regular_card)
    _ = _ := rfl

theorem witness_bound {x : ℕ} (hx : x ∈ witness) : x ≤ 400379100 := by
  obtain ⟨d,hd,h,hh,rfl⟩ := mem_family.mp hx
  have hd' := outer_bound d hd
  by_cases hzero : d = 0
  · subst d
    change h ∈ exceptional at hh
    obtain ⟨r,hr,t,ht,rfl⟩ := mem_family.mp hh
    have limit := zero_bound hr ht
    unfold encode
    omega
  · simp only [outerRows, if_neg hzero] at hh
    obtain ⟨r,hr,t,ht,rfl⟩ := mem_family.mp hh
    have h1 := middle_bound r hr
    have h2 := top_bound t ht
    unfold encode
    omega

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
theorem gap_power : 400379101^400 ≤ 555337^599 := by decide

/-- An explicit zero-based witness covering the collaborator's entire exception interval. -/
theorem finite_witness : ∃ W : Finset ℕ, W.card = 556564 ∧
    (∀ x ∈ W, x ≤ 400379100) ∧ ThreeAPFree (W : Set ℕ) :=
  ⟨witness, witness_card, fun _ h => witness_bound h, witness_free⟩

end Erdos142Zero
#print axioms Erdos142Zero.finite_witness
#print axioms Erdos142Zero.gap_power
