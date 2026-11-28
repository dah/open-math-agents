import TorusBlock
import TorusTransfer
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Erdos142Grid

open Finset Erdos142Torus Erdos142Transfer

variable {p : ℕ} [Fact p.Prime]

private noncomputable def scale (p : ℕ) : ℝ := 80 / p

private theorem scale_pos : 0 < scale p := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold scale
  positivity

noncomputable def coord (x : ZMod p) := (80/(p:ℝ)) * x.val

noncomputable def gridPoint (x : ZMod p × ZMod p) : Point :=
  let t := coord x.1
  let a := coord x.2
  let c : ℤ := if t < 40 then 30 else if a < 30 then 10 else 50
  ⟨t,c,a-c⟩

omit [Fact p.Prime] in
@[simp] private theorem grid_time (x : ZMod p × ZMod p) : (gridPoint x).t=coord x.1 := rfl

omit [Fact p.Prime] in
@[simp] private theorem grid_ord (x : ZMod p × ZMod p) : ordinate (gridPoint x)=coord x.2 := by
  unfold gridPoint ordinate
  dsimp
  abel

noncomputable def gridBlock (p : ℕ) [Fact p.Prime] (s : Shape) (e : ℝ) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact univ.filter (fun x => Separated s e (gridPoint x))

private theorem carry (x y z : ZMod p) (mid : x+z=y+y) :
    ∃ j : ℤ, coord x+coord z-2*coord y=80*j := by
  let t : ℤ := (x.val:ℤ)+(z.val:ℤ)-2*(y.val:ℤ)
  have zero : (t : ZMod p)=0 := by
    simp [t, two_mul, mid]
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp zero
  have real_eq : (x.val:ℝ)+z.val-2*y.val=(p:ℝ)*j := by
    simpa [t] using congrArg (fun a : ℤ => (a:ℝ)) hj
  refine ⟨j,?_⟩
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold coord
  field_simp
  nlinarith [real_eq]

private noncomputable def length (x : ZMod p) : ℝ := x.valMinAbs.natAbs

omit [Fact p.Prime] in
private theorem length_nonneg (x : ZMod p) : 0 ≤ length x := Nat.cast_nonneg _

private theorem short_rep (x z : ZMod p) :
    (scale p * length (z-x))^2 ≤ (coord x-coord z)^2 := by
  let a : ℤ := (z.val:ℤ)-x.val
  have same : ((z-x).valMinAbs : ZMod p)=(a : ZMod p) := by simp [ZMod.coe_valMinAbs, a]
  have le := ZMod.natAbs_min_of_le_div_two p _ _ same (ZMod.natAbs_valMinAbs_le _)
  have mag : length (z-x) ≤ |(z.val:ℝ)-x.val| := by
    calc
      _ ≤ (a.natAbs:ℝ) := Nat.cast_le.mpr le
      _ = _ := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        simp [a]
  calc
    _ ≤ (scale p * |(z.val:ℝ)-x.val|)^2 := by
      apply pow_le_pow_left₀ (mul_nonneg scale_pos.le (length_nonneg _))
      exact mul_le_mul_of_nonneg_left mag scale_pos.le
    _ = _ := by rw [mul_pow, sq_abs]; unfold coord scale; ring

private noncomputable def normSq (x : ZMod p × ZMod p) : ℝ :=
  (scale p * length x.1)^2 + (scale p * length x.2)^2

private theorem grid_midpoint {s : Shape} {e K : ℝ} (he : 0 < e) (emax : e ≤ 20)
    (hK : 0 ≤ K) (cost : 32000 ≤ K*e) {x y z : ZMod p × ZMod p}
    (hx : x ∈ gridBlock p s e) (hy : y ∈ gridBlock p s e) (hz : z ∈ gridBlock p s e)
    (mid : x+z=y+y) :
    normSq (z-x) ≤ linearGapHeight K e (gridPoint x)+linearGapHeight K e (gridPoint z)-
      2*linearGapHeight K e (gridPoint y) := by
  classical
  obtain ⟨i,hi⟩ := carry _ _ _ (congrArg Prod.fst mid)
  obtain ⟨j,hj⟩ := carry _ _ _ (congrArg Prod.snd mid)
  have inside {u} (hu : u ∈ gridBlock p s e) : Separated s e (gridPoint u) := (mem_filter.mp hu).2
  have geom := linear_gap_height he emax hK cost (inside hx) (inside hy) (inside hz)
    (by simpa only [grid_time] using hi) (by simpa only [grid_ord] using hj)
  simp only [grid_time,grid_ord] at geom
  exact (add_le_add (short_rep x.1 z.1) (short_rep x.2 z.2)).trans geom

private def smallResidues (p q : ℕ) : Finset (ZMod p) :=
  (Icc (-(q:ℤ)) (q:ℤ)).image (fun j : ℤ => (j : ZMod p))

omit [Fact p.Prime] in
private theorem residue_card (q : ℕ) : (smallResidues p q).card ≤ 2*q+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

omit [Fact p.Prime] in
private theorem residue_mem (q : ℕ) (a : ZMod p) (h : length a ≤ q) : a ∈ smallResidues p q := by
  have hn : a.valMinAbs.natAbs ≤ q := Nat.cast_le.mp h
  have hi : |a.valMinAbs| ≤ (q:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hn
  exact mem_image.mpr ⟨a.valMinAbs,mem_Icc.mpr (abs_le.mp hi),ZMod.coe_valMinAbs _⟩

/-- The finite grid of the actual polygonal block gives this bound for the
ordinary interval Roth number. Every remaining numerical condition is an
explicit inequality or the cardinality of a specified two-dimensional set. -/
theorem torus_grid_lower (s : Shape) (e K : ℝ) (he : 0 < e) (emax : e ≤ 20)
    (hK : 0 ≤ K) (cost : 32000 ≤ K*e) (d N bins q : ℕ) (hq : 0 < q) (less : N ≤ p)
    (span : d*(10600+140*K) < bins*((80/(p:ℝ)*q)^2/2))
    (room : (N-1)*((2*q+1)^2)^d < (p^2)^d) :
    N*(gridBlock p s e).card^d ≤ bins*((p^2)^d * rothNumberNat N) := by
  classical
  let T := gridBlock p s e
  let E := (smallResidues p q) ×ˢ (smallResidues p q)
  let H := fun x : ZMod p × ZMod p => linearGapHeight K e (gridPoint x)
  let w : ℝ := (scale p*q)^2/2
  have hw : 0 < w := by
    have sc := scale_pos (p := p)
    dsimp [w]
    positivity
  have boundE : E.card ≤ (2*q+1)^2 := by
    simpa [E,pow_two] using Nat.mul_le_mul (residue_card (p := p) q) (residue_card (p := p) q)
  have cg : Fintype.card (ZMod p × ZMod p)=p^2 := by simp [pow_two]
  have rooms : (N-1)*E.card^d < (Fintype.card (ZMod p × ZMod p))^d := by
    rw [cg]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left boundE d)).trans_lt room
  rw [← cg] at ⊢
  apply rectangular_block_projection d N bins T E H normSq _ (10600+140*K) w hw span _ _ _ _ rooms
  · intro x hx y hy z hz eq
    exact grid_midpoint he emax hK cost hx hy hz eq
  · intro x hx
    exact linear_height_range he.le hK (mem_filter.mp hx).2
  · intro u
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro u near
    have sc := scale_pos (p := p)
    have qn : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
    have pair : (scale p*length u.1)^2+(scale p*length u.2)^2 < (scale p*q)^2 := by
      dsimp [normSq,w] at near
      linarith
    have coord_bound {a : ZMod p} (h : (scale p*length a)^2 < (scale p*q)^2) : length a ≤ q := by
      by_contra! bad
      have ge := mul_le_mul_of_nonneg_left bad.le sc.le
      exact (not_le_of_gt h) (pow_le_pow_left₀ (mul_nonneg sc.le qn) ge 2)
    apply mem_product.mpr
    exact ⟨residue_mem q _ (coord_bound (by linarith [sq_nonneg (scale p*length u.2)])),
      residue_mem q _ (coord_bound (by linarith [sq_nonneg (scale p*length u.1)]))⟩
  · intro j hj a b eq
    have bounds := mem_Icc.mp hj
    have nz : (j : ZMod p) ≠ 0 := by
      intro h
      have dvd := (ZMod.natCast_eq_zero_iff j p).mp h
      have pj := Nat.le_of_dvd (show 0 < j by omega) dvd
      omega
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    exact Prod.ext (mul_left_cancel₀ nz (by simpa [nsmul_eq_mul] using left))
      (mul_left_cancel₀ nz (by simpa [nsmul_eq_mul] using right))

end Erdos142Grid
