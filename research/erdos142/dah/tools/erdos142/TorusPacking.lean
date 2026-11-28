import TorusGrid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Erdos142Packing

open Finset Erdos142Torus Erdos142Grid

/-- Numbers of transverse unit cells on each side of the relevant sheet center.
The rational slope is 6/5 and the common mesh is 600. -/
private def radius (i : ℕ) : ℕ :=
  if i < 300 then min 150 ((600+12*i)/20)
  else if 302 ≤ i ∧ i < 500 then min 75 (min ((12*i-2400)/20) ((6000-12*(i+1))/20))
  else 0

private def rowSize (i : ℕ) := if i < 300 then 2*radius i else 4*radius i

private def col (i j : ℕ) : ℕ :=
  if i < 300 then 225-radius i+j
  else if j < 2*radius i then 75-radius i+j else 375-radius i+(j-2*radius i)

private abbrev Cells := (i : Fin 600) × Fin (rowSize i)

private theorem radius_spec (i : ℕ) (j : Fin (rowSize i)) :
    (i < 300 ∧ radius i ≤ 150 ∧ 20*radius i ≤ 600+12*i) ∨
    (302 ≤ i ∧ i < 500 ∧ radius i ≤ 75 ∧ 20*radius i+2400 ≤ 12*i ∧
      20*radius i+12*(i+1) ≤ 6000) := by
  have h := j.isLt
  by_cases lo : i < 300
  · left
    simp only [radius,if_pos lo]
    omega
  · right
    by_cases hi : 302 ≤ i ∧ i < 500
    · simp only [radius,if_neg lo,if_pos hi]
      omega
    · simp [rowSize,radius,lo,hi] at h

private theorem col_inj (i : ℕ) (u v : Fin (rowSize i)) (he : col i u=col i v) : u=v := by
  have spec := radius_spec i u
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  by_cases lo : i < 300
  · simp only [col,if_pos lo] at he
    omega
  · simp only [col,rowSize,if_neg lo] at he hu hv
    by_cases a : (u:ℕ) < 2*radius i <;> by_cases b : (v:ℕ) < 2*radius i <;>
      simp [a,b] at he <;> omega

private theorem col_spec (i : ℕ) (j : Fin (rowSize i)) :
    (i < 300 ∧ 225 ≤ col i j+radius i ∧ col i j+1 ≤ 225+radius i) ∨
    (300 ≤ i ∧ ((75 ≤ col i j+radius i ∧ col i j+1 ≤ 75+radius i) ∨
       (375 ≤ col i j+radius i ∧ col i j+1 ≤ 375+radius i))) := by
  have h := j.isLt
  have spec := radius_spec i j
  by_cases lo : i < 300
  · simp only [col,rowSize,if_pos lo] at h ⊢
    omega
  · simp only [col,rowSize,if_neg lo] at h ⊢
    by_cases a : (j:ℕ) < 2*radius i <;> simp [a] <;> omega

private theorem cols_lt (c : Cells) : col c.1 c.2 < 600 := by
  have s := radius_spec _ c.2
  have t := col_spec _ c.2
  omega

private theorem cell_count : Fintype.card Cells = 105320 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 10000000 in
  decide +kernel

noncomputable def rationalShape : Shape := ⟨8,6/5⟩

variable {p : ℕ} [Fact p.Prime]

private theorem good_cell (x : ZMod p × ZMod p) (c : Cells)
    (tlo : 80*(c.1:ℝ) < 600*coord x.1) (thi : 600*coord x.1 < 80*((c.1:ℝ)+1))
    (alo : 80*(col c.1 c.2:ℝ) < 600*coord x.2)
    (ahi : 600*coord x.2 < 80*((col c.1 c.2:ℝ)+1)) :
    x ∈ gridBlock p rationalShape (2/15) := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  let i : ℕ := c.1
  let r := radius i
  let j := col c.1 c.2
  change 80*(i:ℝ) < 600*coord x.1 at tlo
  change 600*coord x.1 < 80*((i:ℝ)+1) at thi
  change 80*(j:ℝ) < 600*coord x.2 at alo
  change 600*coord x.2 < 80*((j:ℝ)+1) at ahi
  have mag (a : ℕ) (u : ℝ) (q : 80*(a:ℝ)=600*u) (h1 : a ≤ j+r)
      (h2 : j+1 ≤ a+r) : 600*|coord x.2-u| < 80*r := by
    have f1 : (a:ℝ) ≤ j+r := by exact_mod_cast h1
    have f2 : (j:ℝ)+1 ≤ a+r := by exact_mod_cast h2
    rcases abs_cases (coord x.2-u) with h | h <;> rw [h.1] <;> linarith
  rcases radius_spec i c.2 with ⟨start,cap,width⟩ | ⟨start,stop,cap,rise,fall⟩
  · obtain ⟨_,a,b⟩ := (col_spec i c.2).resolve_right (by omega)
    have m := mag 225 30 (by norm_num) a b
    have upper : (i:ℝ)+1 ≤ 300 := by exact_mod_cast (show i+1 ≤ 300 by omega)
    have capR : (r:ℝ) ≤ 150 := by exact_mod_cast cap
    have widR : 20*(r:ℝ) ≤ 600+12*i := by exact_mod_cast width
    have tcut : coord x.1 < 40 := by linarith
    apply Or.inl
    constructor <;> simp [gridPoint,level,rationalShape,tcut] <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  · obtain ⟨_,a⟩ := (col_spec i c.2).resolve_left (by omega)
    have lower : (302:ℝ) ≤ i := by exact_mod_cast start
    have upper : (i:ℝ)+1 ≤ 500 := by exact_mod_cast (show i+1 ≤ 500 by omega)
    have capR : (r:ℝ) ≤ 75 := by exact_mod_cast cap
    have riseR : 20*(r:ℝ)+2400 ≤ 12*i := by exact_mod_cast rise
    have fallR : 20*(r:ℝ)+12*((i:ℝ)+1) ≤ 6000 := by exact_mod_cast fall
    have tcut : ¬coord x.1 < 40 := by linarith
    apply Or.inr
    refine ⟨?_,by simpa [gridPoint] using (show 40+(2:ℝ)/15 ≤ coord x.1 by linarith)⟩
    rcases a with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · have m := mag 75 10 (by norm_num) lo hi
      have ab := abs_le.mp (le_refl |coord x.2-10|)
      have acut : coord x.2 < 30 := by linarith
      constructor <;> simp [gridPoint,level,rationalShape,tcut,acut] <;> linarith
    · have m := mag 375 50 (by norm_num) lo hi
      have ab := abs_le.mp (le_refl |coord x.2-50|)
      have acut : ¬coord x.2 < 30 := by linarith
      constructor <;> simp [gridPoint,level,rationalShape,tcut,acut] <;> linarith

private def digit {L : ℕ} (i : ℕ) (u : Fin L) := i*L+u.val+1

omit [Fact p.Prime] in
private theorem digit_lt {L i : ℕ} (u : Fin L) (hi : i < 600) (hp : p=600*L+1) :
    digit i u < p := by
  have le : digit i u ≤ (i+1)*L := by unfold digit; rw [Nat.add_mul]; omega
  have endpt := Nat.mul_le_mul_right L (show i+1 ≤ 600 by omega)
  omega

private theorem digit_coord {L i : ℕ} (u : Fin L) (hi : i < 600) (hp : p=600*L+1) :
    80*(i:ℝ) < 600*coord (digit i u : ZMod p) ∧
    600*coord (digit i u : ZMod p) < 80*((i:ℝ)+1) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have pr : (p:ℝ) = 600*L+1 := by exact_mod_cast hp
  have ir : (i:ℝ) < 600 := by exact_mod_cast hi
  have ur : (u.val:ℝ)+1 ≤ L := by exact_mod_cast (Nat.succ_le_of_lt u.isLt)
  have u0 := Nat.cast_nonneg (α:=ℝ) u.val
  have i0 := Nat.cast_nonneg (α:=ℝ) i
  unfold coord
  rw [ZMod.val_natCast_of_lt (digit_lt u hi hp)]
  unfold digit
  push_cast
  constructor <;> field_simp <;> rw [pr] <;> nlinarith

private theorem digit_unique {L i j : ℕ} {u v : Fin L} (hi : i < 600) (hj : j < 600)
    (hp : p=600*L+1) (h : (digit i u : ZMod p)=digit j v) : i=j ∧ u=v := by
  have same := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (digit_lt u hi hp),ZMod.val_natCast_of_lt (digit_lt v hj hp)] at same
  have order (a b : ℕ) (x y : Fin L) (ab : a < b) : digit a x < digit b y := by
    have le : digit a x ≤ (a+1)*L := by unfold digit; rw [Nat.add_mul]; omega
    have le' := Nat.mul_le_mul_right L (show a+1 ≤ b by omega)
    unfold digit at *
    omega
  have eq : i=j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (ne_of_lt (order _ _ u v lt) same).elim
    · exact eq
    · exact (ne_of_lt (order _ _ v u gt) same.symm).elim
  subst j
  exact ⟨rfl,Fin.ext (by unfold digit at same; omega)⟩

set_option maxRecDepth 4000 in
/-- A rational inner packing with density 105320/600², above 7/24. Each
open unit cell contains L² prime-grid points whenever p=600L+1. -/
theorem grid_count_lower (L : ℕ) (hp : p=600*L+1) :
    105320*L^2 ≤ (gridBlock p rationalShape (2/15)).card := by
  classical
  let f : Cells × (Fin L × Fin L) → ZMod p × ZMod p := fun x =>
    (digit x.1.1 x.2.1, digit (col x.1.1 x.1.2) x.2.2)
  have inj : Function.Injective f := by
    rintro ⟨⟨i,j⟩,u,v⟩ ⟨⟨i',j'⟩,u',v'⟩ same
    obtain ⟨it,ut⟩ := digit_unique i.isLt i'.isLt hp (congrArg Prod.fst same)
    obtain ⟨jt,vt⟩ := digit_unique (cols_lt ⟨i,j⟩) (cols_lt ⟨i',j'⟩) hp (congrArg Prod.snd same)
    have eq : i=i' := Fin.ext it
    subst i'
    have eqj : j=j' := col_inj _ j j' jt
    change u=u' at ut
    change v=v' at vt
    subst j'
    subst u'
    subst v'
    rfl
  have inside (z) : f z ∈ gridBlock p rationalShape (2/15) := by
    have time := digit_coord z.2.1 z.1.1.isLt hp
    have transverse := digit_coord z.2.2 (cols_lt z.1) hp
    exact good_cell (f z) z.1 time.1 time.2 transverse.1 transverse.2
  let g := fun z => (⟨f z,inside z⟩ : ↥(gridBlock p rationalShape (2/15)))
  have gin : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  have res := Fintype.card_le_of_injective g gin
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,cell_count,pow_two] using res

/-- All assumptions and constants are ordinary integer arithmetic. -/
theorem certified_roth_lower (L d N bins q : ℕ) (hp : p=600*L+1)
    (hq : 0 < q) (less : N ≤ p)
    (span : 168053*d*p^2 < 16*bins*q^2)
    (room : (N-1)*((2*q+1)^2)^d < (p^2)^d) :
    N*(105320*L^2)^d ≤ bins*((p^2)^d * rothNumberNat N) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sr : 168053*(d:ℝ)*p^2 < 16*bins*q^2 := by exact_mod_cast span
  apply (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (grid_count_lower L hp) d)).trans
  apply torus_grid_lower rationalShape (2/15) 240000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) d N bins q hq less _ room
  field_simp
  nlinarith [sr]

end Erdos142Packing
