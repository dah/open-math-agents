import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

namespace Erdos142Doubling

open Finset

local notation "R" => Set.IsAPOfLengthFree.maxCard

private def NoStep (S : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x+i*d ∈ S

/-- The two translations between the library statement and positive-step
progressions use the constructions in the team's lower.R1.H2.R1 and its
H1.R1 reductions. -/
private theorem free_iff {S : Finset ℕ} {k : ℕ} (hk : 1 < k) :
    (S : Set ℕ).IsAPOfLengthFree k ↔ NoStep S k := by
  constructor
  · rintro hf ⟨x,d,hd,all⟩
    let T := (range k).image (fun i => x+i*d)
    have inj : Function.Injective (fun i : ℕ => x+i*d) :=
      fun _ _ e => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
    have hc : T.card = k := by simp [T, card_image_of_injective _ inj]
    have sub : (T : Set ℕ) ⊆ S := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact all i (mem_range.mp hi)
    have ap : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨x,d,by simp [hc],?_⟩
      ext y
      simp [T]
    have hle := hf _ sub ap
    exact (not_le_of_gt hk) (by exact_mod_cast hle)
  · intro free T sub ap
    obtain ⟨x,d,hcard,hterms⟩ := ap
    have member (i : ℕ) (hi : i < k) : x+i*d ∈ T := by
      rw [hterms]
      exact ⟨i,by exact_mod_cast hi,by simp⟩
    have hd : 0 < d := by
      by_contra! hz
      have zero : d=0 := by omega
      have one : T={x} := by
        apply Set.Subset.antisymm
        · rw [hterms, zero]
          rintro _ ⟨i,_,rfl⟩
          simp
        · exact Set.singleton_subset_iff.mpr (by simpa using member 0 (by omega))
      rw [one] at hcard
      have hgt : (1 : ℕ∞) < k := by exact_mod_cast hk
      exact hgt.ne (by simpa using hcard)
    exact (free ⟨x,d,hd,fun i hi => sub (member i hi)⟩).elim

private theorem attained {k : ℕ} (hk : 1 < k) (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧ NoStep S k ∧ S.card = R k n := by
  let C : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 n)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have ne : C.Nonempty := by
    refine ⟨0, ∅, by simp, (free_iff hk).mpr ?_, by simp⟩
    rintro ⟨x,d,_,all⟩
    simpa using all 0 (by omega)
  have bd : BddAbove C := by
    refine ⟨n, ?_⟩
    rintro _ ⟨S,hS,_,rfl⟩
    simpa using card_le_card hS
  obtain ⟨S,hS,hf,hc⟩ := Nat.sSup_mem ne bd
  exact ⟨S,hS,(free_iff hk).mp hf,hc⟩

private theorem cap {k n : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (bound : S ⊆ Icc 1 n) (free : NoStep S k) : S.card ≤ R k n := by
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,bound,(free_iff hk).mpr free,rfl⟩
  refine ⟨n, ?_⟩
  rintro _ ⟨T, hT, _, rfl⟩
  simpa using card_le_card hT

private theorem mono {k : ℕ} (hk : 1 < k) : Monotone (R k) := by
  intro a b hab
  obtain ⟨S,hS,hf,hcard⟩ := attained hk a
  rw [← hcard]
  exact cap hk (fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hS hx)).1,
    (mem_Icc.mp (hS hx)).2.trans hab⟩) hf

private theorem subadd {k : ℕ} (hk : 1 < k) (a b : ℕ) :
    R k (a+b) ≤ R k a + R k b := by
  obtain ⟨S,hS,hf,hcard⟩ := attained hk (a+b)
  rw [← hcard]
  let L := S.filter (· ≤ a)
  let H := S \ L
  let U := H.image (· - a)
  have hL : L ⊆ S := filter_subset _ _
  have left : L.card ≤ R k a := by
    apply cap hk
    · intro x hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hS (hL hx))).1, (mem_filter.mp hx).2⟩
    · rintro ⟨x,d,hd,h⟩
      exact hf ⟨x,d,hd,fun i hi => hL (h i hi)⟩
  have high {x : ℕ} (hx : x ∈ H) : a < x := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge fun low => hn (mem_filter.mpr ⟨hs,low⟩)
  have right : U.card ≤ R k b := by
    apply cap hk
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := high hy
      have := (mem_Icc.mp (hS (mem_sdiff.mp hy).1)).2
      apply mem_Icc.mpr
      omega
    · rintro ⟨x,d,hd,h⟩
      apply hf
      refine ⟨a+x,d,hd,?_⟩
      intro i hi
      obtain ⟨y,hy,eq⟩ := mem_image.mp (h i hi)
      have := high hy
      have yeq : a+x+i*d=y := by change y-a=x+i*d at eq; omega
      rw [yeq]
      exact (mem_sdiff.mp hy).1
  have inj : Set.InjOn (· - a) (H : Set ℕ) := by
    intro x hx y hy he
    have := high hx
    have := high hy
    change x-a=y-a at he
    omega
  have hc : U.card=H.card := card_image_of_injOn inj
  have hp : H.card+L.card=S.card := card_sdiff_add_card_eq_card hL
  omega

/-- Insert a gap of width h. A step at most h cannot cross it. With a
larger step the two component intervals hold at most u and v terms. -/
theorem gap_pack {k : ℕ} (hk : 1 < k) (a b h u v : ℕ)
    (ha : a ≤ u*(h+1)) (hb : b ≤ v*(h+1)) (slots : u+v < k) :
    R k a + R k b ≤ R k (a+h+b) := by
  obtain ⟨L, hL, fL, lc⟩ := attained hk a
  obtain ⟨B, hB, fB, bc⟩ := attained hk b
  rw [← lc, ← bc]
  let t := a+h
  let H := B.image (t+·)
  let S := L ∪ H
  have low {x : ℕ} (hx : x ∈ L) := mem_Icc.mp (hL hx)
  have high {x : ℕ} (hx : x ∈ H) : t < x ∧ x ≤ t+b := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hB hy)
    omega
  have rootHigh {x} (hx : x ∈ H) : x-t ∈ B := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa using hy
  have disj : Disjoint L H := by
    apply disjoint_left.mpr
    intro x hx hh
    have := low hx
    have := high hh
    dsimp [t] at *
    omega
  have mass : S.card=L.card+B.card := by
    rw [show S=L∪H from rfl, card_union_of_disjoint disj,
      show H.card=B.card from card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
  rw [← mass]
  apply cap hk
  · intro x hx
    rcases mem_union.mp hx with l | hh
    · have := low l
      apply mem_Icc.mpr
      omega
    · have := high hh
      apply mem_Icc.mpr
      dsimp [t] at *
      omega
  · rintro ⟨x,d,hd,all⟩
    have h0 : x ∈ S := by simpa using all 0 (by omega)
    have xpos : 0 < x := by
      rcases mem_union.mp h0 with l | hh
      · exact (low l).1
      · have := high hh
        omega
    have short : d ≤ h := by
      by_contra! long
      have us := ha.trans (Nat.mul_le_mul_left u long)
      have vs := hb.trans (Nat.mul_le_mul_left v long)
      have mid : x+u*d ∈ H := (mem_union.mp (all u (by omega))).resolve_left
        (fun l => by have := low l; omega)
      have hm := high mid
      have last : x+(u+v)*d ∈ S := all _ slots
      rw [Nat.add_mul] at last
      rcases mem_union.mp last with l | hh
      · have := low l
        omega
      · have := high hh
        omega
    by_cases left : x ≤ a
    · apply fL
      refine ⟨x,d,hd,?_⟩
      intro i hi
      induction i with
      | zero =>
        simpa using (mem_union.mp h0).resolve_right
          (fun hh => by have := high hh; dsimp [t] at *; omega)
      | succ i ih =>
        have prev := low (ih (by omega))
        exact (mem_union.mp (all (i+1) hi)).resolve_right (fun hh => by
          have := high hh
          have step : (i+1)*d=i*d+d := Nat.succ_mul i d
          dsimp [t] at *
          omega)
    · have first : x ∈ H := (mem_union.mp h0).resolve_left (fun l => left (low l).2)
      have hx := high first
      apply fB
      refine ⟨x-t,d,hd,?_⟩
      intro i hi
      have hh : x+i*d ∈ H := (mem_union.mp (all i hi)).resolve_left
        (fun l => by have := low l; omega)
      have here := rootHigh hh
      have eq : x-t+i*d=x+i*d-t := by omega
      rwa [eq]

theorem separated {k : ℕ} (hk : 3 ≤ k) (a b : ℕ) (hab : b ≤ a) :
    R k a + R k b ≤ R k (2*a+b-1) := by
  have h := gap_pack (by omega : 1 < k) a b (a-1) 1 1
    (by omega) (by omega) (by omega)
  rwa [show a+(a-1)+b=2*a+b-1 by omega] at h

/-- A uniform strict gain at every integer length, including rounding at
each intermediate interval. -/
theorem seven_six {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : 7 * R k n ≤ 6 * R k (2*n) := by
  let t := (n+1)/4
  let a := n-t
  let b := (n+1)/2
  have one := subadd (by omega : 1 < k) a t
  rw [show a+t=n by dsimp [a,t]; omega] at one
  have two := (separated hk t t (by rfl)).trans
    (mono (by omega : 1 < k) (show 2*t+t-1 ≤ a by dsimp [a,t]; omega))
  have three := (mono (by omega : 1 < k) (show n ≤ b+b by dsimp [b]; omega)).trans
    (subadd (by omega : 1 < k) b b)
  have four := (separated hk a b (by dsimp [a,b,t]; omega)).trans
    (mono (by omega : 1 < k) (show 2*a+b-1 ≤ 2*n by dsimp [a,b,t]; omega))
  omega

/-- At length at least 2m, the short block can fill the right-hand end
of the doubled interval. -/
theorem add_complement {k m : ℕ} (hm : 1 ≤ m) (hk : 2*m ≤ k) (n : ℕ) :
    R k n + R k (n-n/m) ≤ R k (2*n) := by
  let t := n/m
  have rem := Nat.mod_lt n (by omega : 0 < m)
  have parts := Nat.mod_add_div n m
  have prod : (m-1)*(t+1)+t+1=m*(t+1) := by
    conv_rhs => rw [show m=(m-1)+1 by omega, Nat.add_mul, one_mul]
    omega
  have entire : n < m*(t+1) := by
    rw [Nat.mul_succ]
    dsimp [t]
    omega
  have small : n-t ≤ (m-1)*(t+1) := by omega
  have fits := gap_pack (by omega : 1 < k) n (n-t) t m (m-1) entire.le small (by omega)
  have tlen : t ≤ n := Nat.div_le_self n m
  rwa [show n+t+(n-t)=2*n by omega] at fits

theorem three_halves {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : 3 * R k n ≤ 2 * R k (2*n) := by
  let b := n-n/2
  have h := add_complement (m := 2) (by decide) hk n
  have h' := (mono (by omega : 1 < k) (show n ≤ b+b by dsimp [b]; omega)).trans
    (subadd (by omega : 1 < k) b b)
  change R k n + R k b ≤ R k (2*n) at h
  omega

/-- Every rational between one and the golden ratio is a uniform doubling
factor from progression length six onwards. Write the factor as (v+u)/v.
The hypothesis is its quadratic inequality with denominators cleared. -/
theorem golden_rational {k u v : ℕ} (hk : 6 ≤ k) (hv : 0 < v)
    (root : u*(2*v+u) ≤ v*(v+u)) (n : ℕ) :
    (v+u)*R k n ≤ v*R k (2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n
      obtain ⟨S,hs,_,hc⟩ := attained (by omega : 1 < k) 0
      have sz := card_le_card hs
      have rz : R k 0=0 := by simpa [hc] using sz
      simp [rz]
    let t := n/3
    let b := n-t
    let N := R k n
    let B := R k b
    let T := R k t
    have smaller := ih t (by dsimp [t]; omega)
    have twice : R k (2*t) ≤ B := mono (by omega : 1 < k) (by dsimp [b,t]; omega)
    have prev : (v+u)*T ≤ v*B := smaller.trans (Nat.mul_le_mul_left _ twice)
    have split := subadd (by omega : 1 < k) b t
    rw [show b+t=n by dsimp [b,t]; omega] at split
    have scale : (v+u)*N ≤ (2*v+u)*B := by
      calc
        _ ≤ (v+u)*(B+T) := Nat.mul_le_mul_left _ split
        _ = (v+u)*B+(v+u)*T := Nat.mul_add _ _ _
        _ ≤ (v+u)*B+v*B := Nat.add_le_add_left prev _
        _ = _ := by ring
    have multiple : (2*v+u)*(u*N) ≤ (2*v+u)*(v*B) := by
      calc
        _ = (u*(2*v+u))*N := by ring
        _ ≤ (v*(v+u))*N := Nat.mul_le_mul_right _ root
        _ = v*((v+u)*N) := by ring
        _ ≤ v*((2*v+u)*B) := Nat.mul_le_mul_left _ scale
        _ = _ := by ring
    have gain : u*N ≤ v*B := Nat.le_of_mul_le_mul_left multiple (by omega)
    have pack := add_complement (m := 3) (by decide) hk n
    calc
      _ = v*N+u*N := Nat.add_mul _ _ _
      _ ≤ v*N+v*B := Nat.add_le_add_left gain _
      _ = v*(N+B) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left v pack

end Erdos142Doubling
