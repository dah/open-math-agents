import Doubling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.NAry
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142Sumsets

open Finset
open scoped Classical

private def candidates (p M b : ℕ) : Finset (ZMod p) :=
  ((range (2*(p-1-b)/M)).image fun j => (↑(M*(j+1)) : ZMod p)) ∪
  ((range (2*b/M)).image fun j => -(↑(M*(j+1)) : ZMod p))

private theorem candidates_card {p M b : ℕ} (hM : 0 < M) (hb : b < p) :
    (candidates p M b).card ≤ 2*(p-1)/M := by
  apply (Nat.le_div_iff_mul_le hM).mpr
  have count : (candidates p M b).card ≤ 2*(p-1-b)/M + 2*b/M := by
    unfold candidates
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))
  have h := Nat.mul_le_mul_right M count
  rw [Nat.add_mul] at h
  have ha := Nat.div_mul_le_self (2*(p-1-b)) M
  have hc := Nat.div_mul_le_self (2*b) M
  omega

private theorem in_candidates {p M b : ℕ} (hM : 0 < M) (hb : b < p)
    (w : ℤ) (ne : w ≠ 0) (dvd : (M : ℤ) ∣ w)
    (lo : -2*(b:ℤ) ≤ w) (hi : w ≤ 2*((p:ℤ)-1-b)) :
    (w : ZMod p) ∈ candidates p M b := by
  obtain ⟨j,rfl⟩ := dvd
  cases j with
  | ofNat j =>
    cases j with
    | zero => simp at ne
    | succ j =>
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨j, mem_range.mpr ?_, ?_⟩
      · have bound : M*(j+1) ≤ 2*(p-1-b) := by
          have e : ((p-1-b:ℕ):ℤ) = (p:ℤ)-1-b := by omega
          have h : (M:ℤ)*(↑(j+1):ℤ) ≤ 2*(↑(p-1-b:ℕ):ℤ) := by rw [e]; exact hi
          exact_mod_cast h
        exact (Nat.le_div_iff_mul_le hM).mpr (by simpa [Nat.mul_comm] using bound)
      · simp
  | negSucc j =>
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨j,mem_range.mpr ?_, ?_⟩
    · have bound : M*(j+1) ≤ 2*b := by
        have e : (Int.negSucc j : ℤ) = -(↑(j+1):ℤ) := by omega
        rw [e, mul_neg] at lo
        exact_mod_cast (show (M:ℤ)*(↑(j+1):ℤ) ≤ 2*b by omega)
      exact (Nat.le_div_iff_mul_le hM).mpr (by simpa [Nat.mul_comm] using bound)
    · have e : (Int.negSucc j : ℤ) = -(↑(j+1):ℤ) := by omega
      simp [e]
      ring

private def aff {p : ℕ} (q : ZMod p × ZMod p) (x : ℤ) : ZMod p :=
  q.1 * (x : ZMod p) + q.2

private def label {p : ℕ} (M : ℕ) (q : ZMod p × ZMod p) (x : ℤ) : ZMod M :=
  ((aff q x).val : ZMod M)

private def hit {p : ℕ} (M : ℕ) (z t : ℤ) (q : ZMod p × ZMod p) : Prop :=
  q.1*((t : ZMod p)-2*(z : ZMod p)) ∈ candidates p M (aff q z).val

private theorem false_implies_hit {p M : ℕ} [Fact p.Prime] (hM : 0 < M)
    {q : ZMod p × ZMod p} (hu : q.1 ≠ 0) (x y z : ℤ)
    (hd : ((x+y:ℤ):ZMod p)-2*(z:ZMod p) ≠ 0)
    (eq : label M q x + label M q y = 2*label M q z) :
    hit M z (x+y) q := by
  let w : ℤ := ((aff q x).val:ℤ) + (aff q y).val - 2*(aff q z).val
  have identity : (w:ZMod p) = q.1*(((x+y:ℤ):ZMod p)-2*(z:ZMod p)) := by
    simp [w,aff]
    ring
  have ne : w ≠ 0 := by
    intro e
    rw [e, Int.cast_zero] at identity
    exact mul_ne_zero hu hd identity.symm
  have modEq : (w:ZMod M) = 0 := by
    simpa [w, label, sub_eq_zero] using eq
  have hx := (aff q x).val_lt
  have hy := (aff q y).val_lt
  have hz := (aff q z).val_lt
  unfold hit
  rw [← identity]
  apply in_candidates hM hz w ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp modEq)
    <;> dsimp [w] <;> omega

private def params (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  (univ.erase 0) ×ˢ univ

private theorem params_card (p : ℕ) [NeZero p] :
    (params p).card = (p-1)*p := by
  simp [params, card_erase_of_mem, ZMod.card]

private theorem hit_card {p M : ℕ} [Fact p.Prime] (hM : 0 < M) (z t : ℤ)
    (hd : (t:ZMod p)-2*(z:ZMod p) ≠ 0) :
    ((params p).filter (hit M z t)).card ≤ p*(2*(p-1)/M) := by
  classical
  let row (b : ZMod p) := ({b}:Finset (ZMod p)) ×ˢ candidates p M b.val
  let encode (q : ZMod p × ZMod p) := (aff q z, q.1*((t:ZMod p)-2*(z:ZMod p)))
  calc
    _ ≤ (univ.biUnion row).card := by
      apply card_le_card_of_injOn encode
      · intro q hq
        exact mem_biUnion.mpr ⟨aff q z,mem_univ _,mem_product.mpr
          ⟨mem_singleton_self _,(mem_filter.mp hq).2⟩⟩
      · intro q _ w _ eq
        have h := congrArg Prod.snd eq
        have same : q.1 = w.1 := mul_right_cancel₀ hd h
        have shift := congrArg Prod.fst eq
        change q.1*(z:ZMod p)+q.2 = w.1*(z:ZMod p)+w.2 at shift
        rw [same] at shift
        exact Prod.ext same (add_left_cancel shift)
    _ ≤ ∑ b : ZMod p, (row b).card := card_biUnion_le
    _ ≤ ∑ _b : ZMod p, 2*(p-1)/M := by
      apply sum_le_sum
      intro b _
      simpa [row] using candidates_card hM b.val_lt
    _ = _ := by simp [ZMod.card]

private noncomputable def badParams {p : ℕ} [NeZero p] (M : ℕ) (S : Finset ℤ) (z : ℤ) :=
  (S.erase (2*z)).biUnion (fun t => (params p).filter (hit M z t))

private theorem badParams_card {p M : ℕ} [Fact p.Prime] (hM : 0 < M)
    (S : Finset ℤ) (z : ℤ) (hz : 2*z ∈ S)
    (hd : ∀ t ∈ S, t ≠ 2*z → (t:ZMod p)-2*(z:ZMod p) ≠ 0) :
    (badParams (p:=p) M S z).card ≤ (S.card-1)*(p*(2*(p-1)/M)) := by
  classical
  calc
    _ ≤ ∑ t ∈ S.erase (2*z), ((params p).filter (hit M z t)).card := card_biUnion_le
    _ ≤ ∑ _t ∈ S.erase (2*z), p*(2*(p-1)/M) := by
      apply sum_le_sum
      intro t ht
      exact hit_card hM z t (hd t (mem_erase.mp ht).2 (mem_erase.mp ht).1)
    _ = _ := by simp [card_erase_of_mem hz]

/-- Counting a finite relation by rows and columns gives a column meeting the
average bound. The multiplier allows the average to be rational. -/
private theorem average_column {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (P : Finset β) (hp : P.Nonempty) (bad : α → Finset β)
    (B C : ℕ) (row : ∀ a ∈ A, B * (bad a).card ≤ C * P.card) :
    ∃ q ∈ P, B * (A.filter fun a => q ∈ bad a).card ≤ C * A.card := by
  classical
  by_contra! h
  have lb := sum_lt_sum_of_nonempty hp h
  have exchange :
      (∑ q ∈ P, (A.filter fun a => q ∈ bad a).card) =
        ∑ a ∈ A, (P.filter fun q => q ∈ bad a).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have count : (∑ q ∈ P, B*(A.filter fun a => q ∈ bad a).card) ≤
      ∑ _a ∈ A, C*P.card := by
    rw [← mul_sum,exchange,mul_sum]
    apply sum_le_sum
    intro a ha
    apply le_trans _ (row a ha)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro q hq
    exact (mem_filter.mp hq).2
  have contra := lb.trans_le count
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at contra
  rw [show P.card*(C*A.card)=A.card*(C*P.card) by ring] at contra
  exact contra.false

/-- A map into a cyclic group reflects every midpoint equation with a retained
center. Its expected deletion bound only uses the number of distinct sums. -/
theorem midpoint_projection (A : Finset ℤ) {M : ℕ} (hM : 0 < M) :
    ∃ φ : ℤ → ZMod M, ∃ Y ⊆ A,
      M*(A.card-Y.card) ≤ 2*((A.image₂ (·+·) A).card-1)*A.card ∧
      ∀ z ∈ Y, ∀ x ∈ A, ∀ y ∈ A, φ x+φ y=2*φ z → x+y=2*z := by
  classical
  let S := A.image₂ (·+·) A
  let H := (A ×ˢ S).sup fun w => (w.2-2*w.1).natAbs
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (H+M+2)
  let : Fact p.Prime := ⟨prime⟩
  have hd (z : ℤ) (hz : z ∈ A) (t : ℤ) (ht : t ∈ S) (ne : t ≠ 2*z) :
      (t:ZMod p)-2*(z:ZMod p) ≠ 0 := by
    intro zero
    have castz : ((t-2*z:ℤ):ZMod p) = 0 := by simpa using zero
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castz
    have notZero : t-2*z ≠ 0 := sub_ne_zero.mpr ne
    have low : p ≤ (t-2*z).natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero dvd notZero
    have high : (t-2*z).natAbs ≤ H :=
      le_sup (f:=fun w : ℤ × ℤ => (w.2-2*w.1).natAbs) (show (z,t) ∈ A ×ˢ S from mem_product.mpr ⟨hz,ht⟩)
    omega
  have hpc := params_card p
  have hp : (params p).Nonempty := by
    rw [← card_pos,hpc]
    have := prime.two_le
    exact Nat.mul_pos (by omega) (by omega)
  have row (z : ℤ) (hz : z ∈ A) :
      M * (badParams (p:=p) M S z).card ≤ 2*(S.card-1)*(params p).card := by
    have hzS : 2*z ∈ S := by
      rw [two_mul]
      exact mem_image₂.mpr ⟨z,hz,z,hz,rfl⟩
    have count := badParams_card hM S z hzS (hd z hz)
    have div := Nat.div_mul_le_self (2*(p-1)) M
    rw [hpc]
    calc
      _ ≤ M*((S.card-1)*(p*(2*(p-1)/M))) := Nat.mul_le_mul_left M count
      _ = ((S.card-1)*p)*((2*(p-1)/M)*M) := by ring
      _ ≤ ((S.card-1)*p)*(2*(p-1)) := Nat.mul_le_mul_left _ div
      _ = _ := by ring
  obtain ⟨q,hq,small⟩ := average_column A (params p) hp (badParams (p:=p) M S) M
    (2*(S.card-1)) row
  let Y := A.filter fun z => q ∉ badParams (p:=p) M S z
  have hu : q.1 ≠ 0 := (mem_erase.mp (mem_product.mp hq).1).1
  refine ⟨label M q, Y,filter_subset _ _, ?_, ?_⟩
  · have partition := A.card_filter_add_card_filter_not (fun z => q ∈ badParams (p:=p) M S z)
    have diff : A.card-Y.card=(A.filter fun z => q ∈ badParams (p:=p) M S z).card := by
      dsimp [Y]
      omega
    rwa [diff]
  · intro z hz x hx y hy eq
    by_contra ne
    have ht : x+y ∈ S := mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩
    have mem := mem_filter.mp hz
    apply mem.2
    apply mem_biUnion.mpr
    refine ⟨x+y, mem_erase.mpr ⟨ne,ht⟩,mem_filter.mpr ⟨hq,?_⟩⟩
    exact false_implies_hit hM hu x y z (hd z mem.1 _ ht ne) eq

/-- In the integers both directions of a progression are allowed. -/
def Free (k : ℕ) (A : Finset ℤ) : Prop :=
  ∀ a d : ℤ, d ≠ 0 → ¬∀ i : ℕ, i < k → a + i*d ∈ A

private def CyclicFree (k M : ℕ) (B : Finset (ZMod M)) : Prop :=
  ∀ a d : ZMod M, d ≠ 0 → ¬∀ i : ℕ, i < k → a + i*d ∈ B

private theorem midpoint_list (x : ℕ → ℤ) (k : ℕ)
    (hm : ∀ i, i+2 < k → x i+x (i+2) = 2*x (i+1)) :
    ∀ i, i < k → x i = x 0 + i*(x 1-x 0) := by
  have step : ∀ i, i+1 < k → x (i+1)-x i = x 1-x 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have a := hm i h
      have b := ih (by omega)
      change x (i+2)-x (i+1) = x 1-x 0
      omega
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have a := ih (by omega)
    have b := step i h
    rw [Nat.cast_succ, add_mul, one_mul]
    omega

private theorem reflects_free {k M : ℕ} (hk : 2 ≤ k)
    {A Y : Finset ℤ} {φ : ℤ → ZMod M} (sub : Y ⊆ A) (free : Free k A)
    (reflects : ∀ z ∈ Y, ∀ x ∈ A, ∀ y ∈ A, φ x+φ y=2*φ z → x+y=2*z) :
    CyclicFree k M (Y.image φ) := by
  classical
  intro a d hd all
  have lift (i : ℕ) : ∃ x : ℤ, i < k → x ∈ Y ∧ φ x = a+i*d := by
    by_cases hi : i < k
    · obtain ⟨z,hz,eq⟩ := mem_image.mp (all i hi)
      exact ⟨z,fun _ => ⟨hz,eq⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose x hx using lift
  have mids (i : ℕ) (hi : i+2 < k) : x i+x (i+2) = 2*x (i+1) := by
    have c := hx (i+1) (by omega)
    have l := hx i (by omega)
    have r := hx (i+2) hi
    apply reflects _ c.1 _ (sub l.1) _ (sub r.1)
    rw [l.2,r.2,c.2]
    push_cast
    ring
  have h0 := hx 0 (by omega)
  have h1 := hx 1 (by omega)
  have nonzero : x 1-x 0 ≠ 0 := by
    intro eq
    have same := congrArg φ (sub_eq_zero.mp eq)
    rw [h1.2,h0.2] at same
    exact hd (by simpa using same)
  apply free (x 0) (x 1-x 0) nonzero
  intro i hi
  rw [← midpoint_list x k mids i hi]
  exact sub (hx i hi).1

private theorem cyclic_image (k : ℕ) (hk : 3 ≤ k) (A : Finset ℤ) (nonempty : A.Nonempty)
    (free : Free k A) {s : ℕ} (budget : (A.image₂ (·+·) A).card ≤ s) :
    ∃ B : Finset (ZMod (4*s)), A.card ≤ 2*B.card ∧ CyclicFree k (4*s) B := by
  classical
  have hs : 0 < s := (card_pos.mpr (nonempty.image₂ nonempty)).trans_le budget
  obtain ⟨φ,Y,sub,small,reflects⟩ := midpoint_projection A (M:=4*s) (by omega)
  have inj : (Y : Set ℤ).InjOn φ := by
    intro x hx z hz same
    have v := reflects z hz x (sub hx) z (sub hz) (by rw [same,two_mul])
    omega
  refine ⟨Y.image φ, ?_, reflects_free (by omega) sub free reflects⟩
  rw [card_image_of_injOn inj]
  have bound := small.trans (Nat.mul_le_mul_right A.card
    (Nat.mul_le_mul_left 2 ((Nat.sub_le _ 1).trans budget)))
  change 4*s*(A.card-Y.card) ≤ 2*s*A.card at bound
  have half : s*(2*(A.card-Y.card)) ≤ s*A.card := by nlinarith only [bound]
  have := (Nat.mul_le_mul_left_iff hs).mp half
  omega

private theorem crop {M : ℕ} [NeZero M] (B : Finset (ZMod M)) (H : ℕ) :
    ∃ t : ZMod M, H*B.card ≤ M*((Icc 1 H).filter fun i : ℕ => t+(i:ZMod M) ∈ B).card := by
  classical
  have fibers (i : ℕ) :
      (univ.filter fun t : ZMod M => t+(i:ZMod M) ∈ B).card = B.card := by
    apply card_bij' (fun t _ => t+(i:ZMod M)) (fun y _ => y-(i:ZMod M))
    · intro t h
      exact (mem_filter.mp h).2
    · intro y hy
      simpa using hy
    · intro t _
      simp
    · intro y _
      simp
  have exchange :
      (∑ t : ZMod M, ((Icc 1 H).filter fun i : ℕ => t+(i:ZMod M) ∈ B).card) = H*B.card := by
    calc
      _ = ∑ i ∈ Icc 1 H, (univ.filter fun t : ZMod M => t+(i:ZMod M) ∈ B).card := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ = _ := by simp [fibers]
  by_contra! fail
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α:=ZMod M)) (fun t _ => fail t)
  rw [← mul_sum,exchange] at lt
  simp [ZMod.card] at lt

private theorem crop_bound {k M H : ℕ} [NeZero M] (hk : 3 ≤ k) (hH : H ≤ M)
    {B : Finset (ZMod M)} (free : CyclicFree k M B) (t : ZMod M) :
    ((Icc 1 H).filter fun i : ℕ => t+(i:ZMod M) ∈ B).card ≤ Set.IsAPOfLengthFree.maxCard k H := by
  classical
  let X := (Icc 1 H).filter fun i : ℕ => t+(i:ZMod M) ∈ B
  have sub : X ⊆ Icc 1 H := filter_subset _ _
  have hf : (X:Set ℕ).IsAPOfLengthFree k := by
    intro T subT ap
    obtain ⟨a,d,hcard,hterms⟩ := ap
    have member (i : ℕ) (hi : i < k) : a+i*d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have dpos : 0 < d := by
      by_contra! hzero
      have zero : d=0 := by omega
      have singleton : T={a} := by
        apply Set.Subset.antisymm
        · rw [hterms,zero]
          rintro _ ⟨i,_,rfl⟩
          simp
        · exact Set.singleton_subset_iff.mpr (by simpa using member 0 (by omega))
      rw [singleton] at hcard
      have hgt : (1:ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
      exact hgt.ne (by simpa using hcard)
    have low : 1 ≤ a := (mem_Icc.mp (sub (subT (by simpa using member 0 (by omega))))).1
    have high : a+d ≤ H := (mem_Icc.mp (sub (subT (by simpa using member 1 (by omega))))).2
    have dmod : (d:ZMod M) ≠ 0 := by
      intro zero
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero
      have := Nat.le_of_dvd dpos dvd
      omega
    exfalso
    apply free (t+(a:ZMod M)) (d:ZMod M) dmod
    intro i hi
    have belongs : t+((a+i*d:ℕ):ZMod M) ∈ B := (mem_filter.mp (subT (member i hi))).2
    simpa [add_assoc] using belongs
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨X,sub,hf,rfl⟩
  refine ⟨H, ?_⟩
  rintro _ ⟨D,subD,_,rfl⟩
  simpa using card_le_card subD

/-- A progression-free set of any diameter fits in extremal cardinality
inside an interval twelve times the size of its sumset. -/
theorem interval_bound {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) (free : Free k A) :
    A.card ≤ Set.IsAPOfLengthFree.maxCard k (12*(A.image₂ (·+·) A).card) := by
  classical
  by_cases ne : A.Nonempty
  · let s := (A.image₂ (·+·) A).card
    have hs : 0 < s := card_pos.mpr (ne.image₂ ne)
    let : NeZero (4*s) := ⟨by omega⟩
    obtain ⟨B,half,hB⟩ := cyclic_image k hk A ne free le_rfl
    obtain ⟨t,window⟩ := crop (M:=4*s) B (4*s)
    have cap := crop_bound (M:=4*s) (H:=4*s) hk le_rfl hB t
    have fit : B.card ≤ Set.IsAPOfLengthFree.maxCard k (4*s) :=
      (Nat.mul_le_mul_left_iff (by omega : 0 < 4*s)).mp
        (window.trans (Nat.mul_le_mul_left _ cap))
    calc
      _ ≤ 2*B.card := half
      _ ≤ 2*Set.IsAPOfLengthFree.maxCard k (4*s) := Nat.mul_le_mul_left 2 fit
      _ ≤ Set.IsAPOfLengthFree.maxCard k (2*(4*s)+4*s-1) := by
        simpa only [two_mul] using Erdos142Doubling.separated hk (4*s) (4*s) le_rfl
      _ ≤ Set.IsAPOfLengthFree.maxCard k (12*s) := Erdos142Doubling.mono (by omega) (by omega)
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- The finite, same-cardinality inequality for the ordinary interval
extremal number in the formal Erdős problem. -/
theorem sumset_bound {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) (free : Free k A) :
    A.card^2 ≤ 8*(A.image₂ (·+·) A).card*Set.IsAPOfLengthFree.maxCard k A.card := by
  classical
  by_cases nonempty : A.Nonempty
  · let s := (A.image₂ (·+·) A).card
    obtain ⟨a,ha⟩ := nonempty
    have nonempty : A.Nonempty := ⟨a,ha⟩
    have hsize : A.card ≤ s := by
      apply card_le_card_of_injOn (fun x => x+a)
      · intro x hx
        exact mem_image₂.mpr ⟨x,hx,a,ha,rfl⟩
      · intro x _ y _ eq
        exact add_right_cancel eq
    have hn := card_pos.mpr nonempty
    let : NeZero (4*s) := ⟨by omega⟩
    obtain ⟨B,half,hB⟩ := cyclic_image k hk A nonempty free le_rfl
    obtain ⟨t,window⟩ := crop (M:=4*s) B A.card
    have bounded := crop_bound (M:=4*s) (H:=A.card) hk (by omega) hB t
    change A.card^2 ≤ 8*s*Set.IsAPOfLengthFree.maxCard k A.card
    calc
      _ ≤ 2*(A.card*B.card) := by nlinarith only [Nat.mul_le_mul_left A.card half]
      _ ≤ 2*((4*s)*Set.IsAPOfLengthFree.maxCard k A.card) :=
        Nat.mul_le_mul_left 2 (window.trans (Nat.mul_le_mul_left _ bounded))
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

/-- A sumset budget at an arbitrary target interval length. The right side is
bounded by a linear function of the number of distinct sums, so one may
average over finite sets of different sizes. -/
theorem arbitrary_window {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) (free : Free k A) (N : ℕ) :
    N*A.card ≤ 8*(max N (A.image₂ (·+·) A).card)*Set.IsAPOfLengthFree.maxCard k N := by
  classical
  by_cases ne : A.Nonempty
  · let s := max N (A.image₂ (·+·) A).card
    have hN : N ≤ s := le_max_left _ _
    have budget : (A.image₂ (·+·) A).card ≤ s := le_max_right _ _
    have hs := (card_pos.mpr (ne.image₂ ne)).trans_le budget
    let : NeZero (4*s) := ⟨by omega⟩
    obtain ⟨B,half,hB⟩ := cyclic_image k hk A ne free budget
    obtain ⟨t,window⟩ := crop (M:=4*s) B N
    have cap := crop_bound (M:=4*s) (H:=N) hk (by omega) hB t
    calc
      _ ≤ N*(2*B.card) := Nat.mul_le_mul_left N half
      _ = 2*(N*B.card) := by ring
      _ ≤ 2*((4*s)*Set.IsAPOfLengthFree.maxCard k N) :=
        Nat.mul_le_mul_left 2 (window.trans (Nat.mul_le_mul_left _ cap))
      _ = _ := by change _ = 8*s*_ ; ring
  · simp [not_nonempty_iff_eq_empty.mp ne]

end Erdos142Sumsets

#print axioms Erdos142Sumsets.midpoint_projection
#print axioms Erdos142Sumsets.interval_bound
#print axioms Erdos142Sumsets.sumset_bound
#print axioms Erdos142Sumsets.arbitrary_window
