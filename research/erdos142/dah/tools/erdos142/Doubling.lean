import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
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

/-- A step coprime to m visits every residue in its first m terms. -/
private theorem visits_residue {m d : ℕ} (hm : 0 < m) (hd : m.Coprime d)
    (x y : ℕ) (hy : y < m) : ∃ i < m, (x+i*d)%m=y := by
  let f := fun i : ℕ => (x+i*d)%m
  have inj : Set.InjOn f (↑(range m)) := by
    intro i hi j hj h
    have eq : x+i*d ≡ x+j*d [MOD m] := h
    have e := Nat.ModEq.cancel_right_of_coprime hd (eq.add_left_cancel' x)
    exact e.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have sub : (range m).image f ⊆ range m := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have onto := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have member : y ∈ (range m).image f := by rw [onto]; exact mem_range.mpr hy
  obtain ⟨i,hi,h⟩ := mem_image.mp member
  exact ⟨i,mem_range.mp hi,h⟩

/-- Expand every point into p adjacent points and delete the least frequent
class modulo a power of p. The remaining set can have no k-term progression. -/
theorem prime_dilation {k p t : ℕ} (hk : 1 < k) (hp : Nat.Prime p)
    (hfit : p^t ≤ k) (n : ℕ) :
    (p^t-1)*(p*R k n) ≤ p^t * R k (p*n) := by
  let m := p^t
  have hm : 0 < m := pow_pos hp.pos _
  obtain ⟨A,hA,fA,ac⟩ := attained hk n
  let enc : ℕ × ℕ → ℕ := fun v => p*(v.1-1)+v.2+1
  let S := (A ×ˢ range p).image enc
  have decode {a j : ℕ} (ha : a ∈ A) (hj : j < p) :
      (enc (a,j)-1)/p+1=a := by
    have a1 := (mem_Icc.mp (hA ha)).1
    simp only [enc, Nat.add_sub_cancel, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt hj, Nat.add_zero]
    omega
  have inj : Set.InjOn enc ↑(A ×ˢ range p) := by
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj eq
    obtain ⟨ha,hi⟩ := mem_product.mp hai
    obtain ⟨hb,hj⟩ := mem_product.mp hbj
    have same : a=b := by
      calc
        a = (enc (a,i)-1)/p+1 := (decode ha (mem_range.mp hi)).symm
        _ = (enc (b,j)-1)/p+1 := by rw [eq]
        _ = b := decode hb (mem_range.mp hj)
    subst b
    dsimp [enc] at eq
    have : i=j := by omega
    rw [this]
  have sc : S.card=p*R k n := by
    dsimp [S]
    rw [card_image_of_injOn inj, card_product, card_range, ac, Nat.mul_comm]
  have inside : S ⊆ Icc 1 (p*n) := by
    intro x hx
    obtain ⟨⟨a,j⟩,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨am,jm⟩ := mem_product.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hA am)
    change 1 ≤ a at lo
    change a ≤ n at hi
    have jb : j < p := mem_range.mp jm
    have bound := Nat.mul_le_mul_left p hi
    have full : p*(a-1)+p=p*a := by
      rw [← Nat.mul_succ, show (a-1).succ=a by omega]
    apply mem_Icc.mpr
    change 1 ≤ p*(a-1)+j+1 ∧ p*(a-1)+j+1 ≤ p*n
    omega
  have source {x : ℕ} (hx : x ∈ S) : (x-1)/p+1 ∈ A := by
    obtain ⟨⟨a,j⟩,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨am,jm⟩ := mem_product.mp ha
    rw [decode am (mem_range.mp jm)]
    exact am
  obtain ⟨y,hy,small⟩ := exists_card_fiber_lt_of_card_lt_mul
    (s := S) (t := range m) (f := fun z => z%m)
    (n := S.card/m+1) (by simpa using Nat.lt_mul_div_succ S.card hm)
  let bad := S.filter (fun z => z%m=y)
  let kept := S \ bad
  have retained {x : ℕ} (hx : x ∈ kept) : x ∈ S ∧ x%m≠y := by
    obtain ⟨hs,hb⟩ := mem_sdiff.mp hx
    exact ⟨hs,fun e => hb (mem_filter.mpr ⟨hs,e⟩)⟩
  have free : NoStep kept k := by
    rintro ⟨x,d,hd,all⟩
    by_cases dv : p ∣ d
    · obtain ⟨e,rfl⟩ := dv
      have epos : 0 < e := Nat.pos_of_mul_pos_left hd
      have start : x ∈ kept := by simpa using all 0 (by omega)
      have xpos := (mem_Icc.mp (inside (retained start).1)).1
      apply fA
      refine ⟨(x-1)/p+1,e,epos,?_⟩
      intro i hi
      have orig := source (retained (all i hi)).1
      have form : x+i*(p*e)-1=(x-1)+p*(i*e) := by
        rw [show i*(p*e)=p*(i*e) by ring]
        omega
      rw [form,Nat.add_mul_div_left _ _ hp.pos] at orig
      convert orig using 1
      omega
    · have cop : m.Coprime d := (hp.coprime_iff_not_dvd.mpr dv).pow_left t
      obtain ⟨i,hi,eq⟩ := visits_residue hm cop x y (mem_range.mp hy)
      exact (retained (all i (hi.trans_le hfit))).2 eq
  have card := cap hk (fun x hx => inside (retained hx).1) free
  have split : kept.card+bad.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have few : m*bad.card ≤ S.card := by
    apply (Nat.mul_le_mul_left m (show bad.card ≤ S.card/m from Nat.le_of_lt_succ small)).trans
    exact Nat.mul_div_le _ _
  have sum := congrArg (m*·) split
  simp only [Nat.mul_add] at sum
  have pred : (m-1)*S.card+S.card=m*S.card := by
    rw [← Nat.succ_mul, show (m-1).succ=m by omega]
  have target : (m-1)*S.card ≤ m*kept.card := by omega
  rw [sc] at target
  exact target.trans (Nat.mul_le_mul_left m card)

private theorem subadd_multiple {k : ℕ} (hk : 1 < k) (q n : ℕ) :
    R k (q*n) ≤ q*R k n := by
  induction q with
  | zero =>
    obtain ⟨S,hS,_,hc⟩ := attained hk 0
    have bound := card_le_card hS
    simpa [hc] using bound
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (subadd hk _ _).trans (Nat.add_le_add_right ih _)

/-- After scaling to any prime between q and k, the unused intervals can
cost at most one old extremal set apiece. -/
theorem scale_before_prime {k p q : ℕ} (hp : Nat.Prime p) (hq : 1 ≤ q)
    (hqp : q ≤ p) (hpk : p ≤ k) (n : ℕ) :
    (q-1)*R k n ≤ R k (q*n) := by
  have hk : 1 < k := hp.one_lt.trans_le hpk
  have prime := prime_dilation (t := 1) hk hp (by simpa using hpk) n
  simp only [pow_one] at prime
  rw [Nat.mul_left_comm] at prime
  have full := Nat.le_of_mul_le_mul_left prime hp.pos
  have tail := subadd_multiple hk (p-q) n
  have split := subadd hk (q*n) ((p-q)*n)
  rw [← Nat.add_mul, show q+(p-q)=p by omega] at split
  have pred : p-1=(q-1)+(p-q) := by omega
  rw [pred,Nat.add_mul] at full
  omega

/-- Uniformly over n, the doubling factor is at least 2-1/(m-1)
whenever k ≥ 2m and m ≥ 2. -/
theorem long_progression_doubling {k m : ℕ} (hm : 2 ≤ m) (hk : 2*m ≤ k) (n : ℕ) :
    (2*(m-1)-1)*R k n ≤ (m-1)*R k (2*n) := by
  let q := m-1
  let t := n/m
  let b := n-t
  have hq : 1 ≤ q := by dsimp [q]; omega
  obtain ⟨p,hp,large,small⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hpk : p ≤ k := by dsimp [q] at small; omega
  have kb : 1 < k := by omega
  have len : q*t ≤ b := by
    have h := Nat.mul_div_le n m
    have id : q*t+t=m*t := by rw [← Nat.succ_mul, show q.succ=m by dsimp [q]; omega]
    change m*t ≤ n at h
    dsimp only [b]
    omega
  have earlier := (scale_before_prime hp hq large.le hpk t).trans (mono kb len)
  have split := subadd kb b t
  have tlen : t ≤ n := Nat.div_le_self n m
  rw [show b+t=n by dsimp [b]; omega] at split
  have part : (q-1)*R k n ≤ q*R k b := calc
    _ ≤ (q-1)*(R k b+R k t) := Nat.mul_le_mul_left _ split
    _ = (q-1)*R k b+(q-1)*R k t := Nat.mul_add _ _ _
    _ ≤ (q-1)*R k b+R k b := Nat.add_le_add_left earlier _
    _ = q*R k b := by rw [← Nat.succ_mul, show (q-1).succ=q by omega]
  have grow := add_complement (by omega : 1 ≤ m) hk n
  change (2*q-1)*R k n ≤ q*R k (2*n)
  calc
    _ = q*R k n + (q-1)*R k n := by rw [← Nat.add_mul, show q+(q-1)=2*q-1 by omega]
    _ ≤ q*R k n+q*R k b := Nat.add_le_add_left part _
    _ = q*(R k n+R k b) := (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ grow

/-- Every point is available before a first k-term progression fits. -/
theorem full_before_length {n k : ℕ} (hk : 1 < k) (short : n < k) : R k n=n := by
  obtain ⟨S,hs,_,sc⟩ := attained hk n
  have ub := card_le_card hs
  have free : NoStep (Icc 1 n) k := by
    rintro ⟨x,d,hd,h⟩
    have lo := (mem_Icc.mp (h 0 (by omega))).1
    have hi := (mem_Icc.mp (h (k-1) (by omega))).2
    have span := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_one] at *
    omega
  have lb := cap hk (show Icc 1 n ⊆ Icc 1 n from fun _ h => h) free
  apply Nat.le_antisymm
  · simpa [sc] using ub
  · simpa using lb

/-- At the first one or two lengths permitting a k-term progression,
deleting 2 hits every such progression. -/
theorem first_loss {k N : ℕ} (hk : 3 ≤ k) (lo : k ≤ N) (hi : N ≤ k+1) :
    R k N=N-1 := by
  have kb : 1 < k := by omega
  obtain ⟨S,hs,fS,sc⟩ := attained kb N
  have proper : S ≠ Icc 1 N := by
    rintro rfl
    apply fS
    refine ⟨1,1,by decide,?_⟩
    intro i lt
    apply mem_Icc.mpr
    simp only [Nat.mul_one]
    omega
  have upper := card_lt_card (ssubset_of_subset_of_ne hs proper)
  have two : 2 ∈ Icc 1 N := mem_Icc.mpr ⟨by decide,by omega⟩
  let A := (Icc 1 N).erase 2
  have free : NoStep A k := by
    rintro ⟨x,d,hd,h⟩
    have first := mem_erase.mp (h 0 (by omega))
    have last := mem_erase.mp (h (k-1) (by omega))
    have start := (mem_Icc.mp first.2).1
    have finish := (mem_Icc.mp last.2).2
    simp only [Nat.zero_mul,Nat.add_zero] at first start
    have step : d=1 := by
      by_contra diff
      have lower := Nat.mul_le_mul_left (k-1) (show 2 ≤ d by omega)
      omega
    subst d
    simp only [Nat.mul_one] at finish
    have xone : x=1 := by omega
    have hit := (mem_erase.mp (h 1 (by omega))).1
    omega
  have lower := cap kb (erase_subset 2 (Icc 1 N)) free
  have ac : A.card=N-1 := by simp [A,card_erase_of_mem two]
  rw [ac] at lower
  simp [sc] at upper
  omega

end Erdos142Doubling
