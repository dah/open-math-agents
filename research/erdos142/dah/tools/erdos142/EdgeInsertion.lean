import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

namespace Erdos142Edge

open Finset

def FourFree (s : Finset ℤ) : Prop :=
  ∀ x d : ℤ, 0 < d → x ∈ s → x+d ∈ s → x+2*d ∈ s → x+3*d ∈ s → False

/-- An increasing triple is specified by its first two terms. -/
def triples (s : Finset ℤ) : Finset (ℤ × ℤ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ 2*p.2-p.1 ∈ s

/-- The predecessor of the triple with first two terms `p.1` and `p.2`. -/
def predecessor (p : ℤ × ℤ) : ℤ := 2*p.1-p.2

def hits (pairs : Finset (ℤ × ℤ)) (b : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  pairs.filter fun p => predecessor p - t ∈ b

/-- Some translate of a finite set meets few of the specified predecessors. -/
theorem sparse_hits (pairs : Finset (ℤ × ℤ)) (b shifts : Finset ℤ)
    (hne : shifts.Nonempty) : ∃ t ∈ shifts,
    shifts.card * (hits pairs b t).card ≤ b.card * pairs.card := by
  obtain ⟨t, ht, hmin⟩ := shifts.exists_min_image (fun j => (hits pairs b j).card) hne
  refine ⟨t, ht, ?_⟩
  have fiber (p : ℤ × ℤ) : (shifts.filter fun j => predecessor p - j ∈ b).card ≤ b.card := by
    apply card_le_card_of_injOn (fun j => predecessor p - j)
    · intro j hj
      exact (mem_filter.mp hj).2
    · intro i _ j _ hij
      dsimp at hij
      omega
  have swap : ∑ j ∈ shifts, (hits pairs b j).card =
      ∑ p ∈ pairs, (shifts.filter fun j => predecessor p - j ∈ b).card := by
    simp_rw [hits, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  calc
    shifts.card * (hits pairs b t).card = ∑ _j ∈ shifts, (hits pairs b t).card := by simp
    _ ≤ ∑ j ∈ shifts, (hits pairs b j).card := sum_le_sum hmin
    _ = _ := swap
    _ ≤ ∑ _p ∈ pairs, b.card := sum_le_sum (fun p _ => fiber p)
    _ = b.card * pairs.card := by simp [Nat.mul_comm]

/-- Insert a short set to the left of a four-free suffix. Delete the first term
of each suffix triple whose predecessor the insertion would supply. -/
theorem separated_insertion (s b : Finset ℤ) (t width : ℤ)
    (hs : FourFree s) (hb : FourFree b) (hw : 0 ≤ width)
    (hbnd : ∀ y ∈ b, 0 ≤ y ∧ y < width) (hsep : ∀ x ∈ s, t+3*width ≤ x) :
    FourFree ((b.image (fun y => y+t)) ∪ (s \ (hits (triples s) b t).image Prod.fst)) := by
  let planted := b.image (fun y => y+t)
  let kept := s \ (hits (triples s) b t).image Prod.fst
  have from_plant {u : ℤ} (hu : u ∈ planted) : u-t ∈ b := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    simpa using hv
  have plant_bounds {u : ℤ} (hu : u ∈ planted) : t ≤ u ∧ u < t+width := by
    have := hbnd _ (from_plant hu)
    omega
  have in_suffix {u : ℤ} (hu : u ∈ kept) : u ∈ s := (mem_sdiff.mp hu).1
  have left_of_suffix {u : ℤ} (hu : u ∈ planted ∪ kept) (hlt : u < t+3*width) : u ∈ planted := by
    rcases mem_union.mp hu with h | h
    · exact h
    · have := hsep _ (in_suffix h)
      omega
  have right_of_plant {u : ℤ} (hu : u ∈ planted ∪ kept) (hle : t+width ≤ u) : u ∈ kept := by
    rcases mem_union.mp hu with h | h
    · have := plant_bounds h
      omega
    · exact h
  intro x d hd h0 h1 h2 h3
  change x ∈ planted ∪ kept at h0
  rcases mem_union.mp h0 with hx | hx
  · rcases mem_union.mp h1 with hy | hy
    · have bx := plant_bounds hx
      have by₁ := plant_bounds hy
      have hz := from_plant (left_of_suffix h2 (by omega))
      have hw' := from_plant (left_of_suffix h3 (by omega))
      apply hb (x-t) d hd (from_plant hx)
      · convert from_plant hy using 1
        omega
      · convert hz using 1
        omega
      · convert hw' using 1
        omega
    · have by₁ := hsep _ (in_suffix hy)
      have hz := in_suffix (right_of_plant h2 (by omega))
      have hw' := in_suffix (right_of_plant h3 (by omega))
      have hp : (x+d, x+2*d) ∈ hits (triples s) b t := by
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨in_suffix hy, hz⟩, by dsimp; omega, ?_⟩, ?_⟩
        · convert hw' using 1
          dsimp
          omega
        · convert from_plant hx using 1
          dsimp [predecessor]
          omega
      exact (mem_sdiff.mp hy).2 (mem_image_of_mem Prod.fst hp)
  · have bx := hsep _ (in_suffix hx)
    exact hs x d hd (in_suffix hx) (in_suffix (right_of_plant h1 (by omega)))
      (in_suffix (right_of_plant h2 (by omega))) (in_suffix (right_of_plant h3 (by omega)))

theorem edge_insertion (s b shifts : Finset ℤ) (width : ℤ) (hne : shifts.Nonempty)
    (hs : FourFree s) (hb : FourFree b) (hw : 0 ≤ width)
    (hbnd : ∀ y ∈ b, 0 ≤ y ∧ y < width)
    (hsep : ∀ t ∈ shifts, ∀ x ∈ s, t+3*width ≤ x) :
    ∃ t ∈ shifts, ∃ removed ⊆ s, shifts.card * removed.card ≤ b.card * (triples s).card ∧
      FourFree ((b.image (fun y => y+t)) ∪ (s \ removed)) := by
  obtain ⟨t, ht, cost⟩ := sparse_hits (triples s) b shifts hne
  refine ⟨t, ht, (hits (triples s) b t).image Prod.fst, ?_, ?_,
    separated_insertion s b t width hs hb hw hbnd (hsep t ht)⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · exact (Nat.mul_le_mul_left _ card_image_le).trans cost

private theorem triples_mono {s h : Finset ℤ} (inc : s ⊆ h) : triples s ⊆ triples h := by
  intro p hp
  obtain ⟨hpair, hlt, hlast⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hpair
  exact mem_filter.mpr ⟨mem_product.mpr ⟨inc hx, inc hy⟩, hlt, inc hlast⟩

private theorem translated_triples {b a : Finset ℤ} (t : ℤ)
    (inc : ∀ x ∈ b, x+t ∈ a) : (triples b).card ≤ (triples a).card := by
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1+t, p.2+t))
  · intro p hp
    obtain ⟨hpair, hlt, hlast⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hpair
    refine mem_filter.mpr ⟨mem_product.mpr ⟨inc _ hx, inc _ hy⟩, by dsimp; omega, ?_⟩
    convert inc _ hlast using 1
    dsimp
    omega
  · intro p _ q _ he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    dsimp at he₁ he₂
    exact Prod.ext (by omega) (by omega)

private theorem interval_size (n : ℕ) : (Ico (0 : ℤ) n).card = n := by simp [Int.card_Ico]

/-- A four-free set in an interval can acquire all the triples of any four-free
width-`u²` example while changing at most `2*u³+4*u²` of its sites. -/
theorem perturbation (u n : ℕ) (hu : 0 < u) (hfit : u^3+3*u^2 ≤ n)
    (h b : Finset ℤ) (hh : FourFree h) (hb : FourFree b)
    (hbound : h ⊆ Ico (0 : ℤ) n) (bbound : b ⊆ Ico (0 : ℤ) (↑(u^2 : ℕ) : ℤ)) :
    ∃ a ⊆ Ico (0 : ℤ) n, FourFree a ∧ (triples b).card ≤ (triples a).card ∧
      (h \ a).card + (a \ h).card ≤ 2*u^3+4*u^2 := by
  by_cases already : (triples b).card ≤ (triples h).card
  · exact ⟨h, hbound, hh, already, by simp⟩
  let m := u^2
  let l := u^3
  let cut := l+3*m
  let shifts := Ico (0 : ℤ) l
  let front := Ico (0 : ℤ) cut
  let s := h \ front
  have hl : 0 < l := Nat.pow_pos hu
  have hc : (cut : ℤ) = (l : ℤ)+3*(m : ℤ) := by simp [cut]
  have sb : s ⊆ h := sdiff_subset
  have hs : FourFree s := fun x d hd h₀ h₁ h₂ h₃ => hh x d hd (sb h₀) (sb h₁) (sb h₂) (sb h₃)
  have sep (t : ℤ) (ht : t ∈ shifts) (x : ℤ) (hx : x ∈ s) : t+3*(m : ℤ) ≤ x := by
    have hnn := (mem_Ico.mp (hbound (sb hx))).1
    have ht' := (mem_Ico.mp ht).2
    have hn := (mem_sdiff.mp hx).2
    change x ∉ Ico (0 : ℤ) cut at hn
    rw [mem_Ico] at hn
    omega
  have hne : shifts.Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hl⟩⟩
  obtain ⟨t, ht, rem, _, cost, free⟩ := edge_insertion s b shifts m hne hs hb
    (by exact_mod_cast Nat.zero_le m) (fun y hy => mem_Ico.mp (bbound hy)) sep
  let planted := b.image (fun y => y+t)
  let a := planted ∪ (s \ rem)
  have bsize : b.card ≤ m := (card_le_card bbound).trans_eq (interval_size m)
  have psize : planted.card ≤ m := card_image_le.trans bsize
  have tsize : (triples s).card ≤ m*m := calc
    _ ≤ (triples h).card := card_le_card (triples_mono sb)
    _ ≤ (triples b).card := by omega
    _ ≤ (b ×ˢ b).card := card_filter_le _ _
    _ ≤ m*m := by rw [card_product]; exact Nat.mul_le_mul bsize bsize
  have remsize : rem.card ≤ l := by
    apply Nat.le_of_mul_le_mul_left _ hl
    calc l*rem.card = shifts.card*rem.card := by rw [interval_size]
         _ ≤ b.card*(triples s).card := cost
         _ ≤ m*(m*m) := Nat.mul_le_mul bsize tsize
         _ = l*l := by dsimp [m, l]; ring
  have abounds : a ⊆ Ico (0 : ℤ) n := by
    intro x hx
    rcases mem_union.mp hx with hpl | hkept
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hpl
      have by' := mem_Ico.mp (bbound hy)
      have bt := mem_Ico.mp ht
      have fit : (cut : ℤ) ≤ n := by exact_mod_cast hfit
      change 0 ≤ y ∧ y < (m : ℤ) at by'
      apply mem_Ico.mpr
      omega
    · exact hbound (sb (mem_sdiff.mp hkept).1)
  have losses : h \ a ⊆ front ∪ rem := by
    intro x hx
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    by_contra! outside
    rw [mem_union, not_or] at outside
    exact hn (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hm, outside.1⟩, outside.2⟩))
  have gains : a \ h ⊆ planted := by
    intro x hx
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp ha).resolve_right (fun hkept => hn (sb (mem_sdiff.mp hkept).1))
  refine ⟨a, abounds, free, translated_triples t (fun y hy => mem_union_left _ (mem_image_of_mem _ hy)), ?_⟩
  have loss_bound := (card_le_card losses).trans (card_union_le front rem)
  have gain_bound := (card_le_card gains).trans psize
  have prefix_size : front.card = cut := interval_size cut
  change _ ≤ 2*l+4*m
  dsimp [cut] at prefix_size
  omega

end Erdos142Edge
