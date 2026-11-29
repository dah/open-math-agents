import TorusWeighted
import Mathlib.Analysis.Real.Sqrt

namespace Erdos142TorusProduct

open Erdos142Torus

/-- A point in the triangular sum region is the double of a point on the
terminal high sheet. The input coordinates r,a are in the unit torus. -/
theorem triangle_lift {v r a : ℝ} (v0 : 6/5 ≤ v) (v1 : v ≤ 5/4)
    (r0 : 1/3 < r) (r1 : r < 2/3) (width : |a-1/4| < v*(2/3-r)/2) :
    High ⟨80*(1/2-v/3),v⟩ ⟨40*(1+r),10,40*(a-1/4)⟩ := by
  have mag : |40*(a-1/4)| = 40*|a-1/4| := by rw [abs_mul]; norm_num
  have vp : 0 ≤ v := by linarith
  have cap := mul_le_mul (show v ≤ 5/4 from v1) (show 2/3-r ≤ 1/3 by linarith)
    (show 0 ≤ 2/3-r by linarith) (by norm_num : (0:ℝ) ≤ 5/4)
  have order := mul_nonneg vp (show 0 ≤ 2*r-1/3 by linarith)
  constructor
  · exact Or.inl rfl
  · dsimp; linarith
  · dsimp; linarith
  · dsimp; rw [mag]; nlinarith only [width,cap]
  · dsimp [level]; rw [mag]; nlinarith only [width]
  · dsimp [level]; rw [mag]; nlinarith only [width,order]

/-- The terminal high midpoint forces both endpoints high and gives the
ordinary identity between their distances from the terminal time. -/
theorem terminal_pair {s : Shape} {x y z : Point} {i j : ℤ}
    (hx : Block s x) (hy : Block s y) (hz : Block s z)
    (xend : x.t ≤ 200/3) (zend : z.t ≤ 200/3) (late : 160/3 < y.t)
    (ht : x.t+z.t-2*y.t=80*(i:ℝ))
    (ha : ordinate x+ordinate z-2*ordinate y=80*(j:ℝ)) :
    High s x ∧ High s z ∧ (200/3-x.t)+(200/3-z.t)=2*(200/3-y.t) := by
  have ni : i ≠ -1 := by
    rintro rfl
    push_cast at ht
    exact no_upward hx hy hz ha (by linarith)
  have left : (-2:ℝ) < (i:ℝ) := by
    linarith [(time_range hx).1,(time_range hz).1,(time_range hy).2]
  have right : (i:ℝ) < 1 := by linarith
  have lo : (-2:ℤ) < i := by exact_mod_cast left
  have hi : i < (1:ℤ) := by exact_mod_cast right
  rw [show i=0 by omega,Int.cast_zero,mul_zero] at ht
  refine ⟨hx.resolve_left (fun l => ?_),hz.resolve_left (fun l => ?_),by linarith⟩
  · linarith [l.stop]
  · linarith [l.stop]

/-- Two marker points in the auxiliary rectangle extrapolate outside the
ordinary block's transverse support. -/
theorem auxiliary_gap {a b : ℝ} (a0 : 5/6 < a) (a1 : a < 11/12)
    (b0 : 5/6 < b) (b1 : b < 11/12) : 3/4 < 2*a-b ∧ 2*a-b < 1 := by
  constructor <;> linarith

/-- In a tuple whose component deficits add in every coordinate, one endpoint
falls in the deleted set whenever the midpoint satisfies the marker cutoff. -/
theorem endpoint_sum {ι : Type*} [Fintype ι] {s t h : ι → ℝ} {cutoff : ℝ}
    (add : ∀ i, s i+t i=h i) (marker : ∑ i, h i ≤ 2*cutoff) :
    (∑ i, s i) ≤ cutoff ∨ (∑ i, t i) ≤ cutoff := by
  have sm : (∑ i, s i)+(∑ i, t i)=∑ i, h i := by rw [← Finset.sum_add_distrib]; simp_rw [add]
  by_contra! large
  linarith [large.1,large.2]

/-- On the selected lower inverse sheet of the triangle, a second marker and
an ordinary extrapolated endpoint force a doubling in the distance from an edge. -/
theorem low_sheet_growth {v hy hz dy dz : ℝ} {x : Point} {i j : ℤ}
    (v0 : 6/5 ≤ v) (v1 : v ≤ 5/4) (hy0 : 0 < hy) (hz0 : 0 < hz)
    (hy1 : hy < 1/3) (hz1 : hz < 1/3)
    (wy : |dy| < v*hy/2) (wz : |dz| < v*hz/2)
    (hx : Block ⟨80*(1/2-v/3), v⟩ x)
    (ht : x.t/80-(1/3-hy+hz/2)=(i:ℝ))
    (ha : ordinate x/80-(1/8+dy-dz/2)=(j:ℝ)) :
    2*(hy/2-dy/v) < hz/2-dz/v := by
  have xt := time_range hx
  have rawt : 0 < 1/3-hy+hz/2 ∧ 1/3-hy+hz/2 < 1/2 := by constructor <;> linarith
  have im : (-1:ℝ) < (i:ℝ) ∧ (i:ℝ) < 1 := by
    constructor <;> linarith [xt.1,xt.2,rawt.1,rawt.2]
  have ii : (-1:ℤ) < i ∧ i < 1 := by exact_mod_cast im
  rw [show i=0 by omega,Int.cast_zero] at ht
  have low : Low ⟨80*(1/2-v/3), v⟩ x := hx.resolve_right (fun h => by linarith [h.start,rawt.2])
  have xy := abs_lt.mp low.width
  have yr := abs_lt.mp wy
  have zr := abs_lt.mp wz
  have dycap := mul_le_mul v1 hy1.le hy0.le (by norm_num : (0:ℝ) ≤ 5/4)
  have dzcap := mul_le_mul v1 hz1.le hz0.le (by norm_num : (0:ℝ) ≤ 5/4)
  have ord : ordinate x=30+x.u := by unfold ordinate; rw [low.center]; norm_num
  have jm : (-1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := by
    constructor <;> linarith [yr.1,yr.2,zr.1,zr.2,xy.1,xy.2]
  have jj : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast jm
  rw [show j=0 by omega,Int.cast_zero,ord] at ha
  have rise := low.rise
  dsimp [level] at rise
  have tval : x.t=80*(1/3-hy+hz/2) := by linarith
  rw [tval] at rise
  have neg := neg_le_abs x.u
  have vp : 0 < v := by linarith
  apply (mul_lt_mul_iff_of_pos_right vp).mp
  field_simp
  nlinarith [neg]

noncomputable def baseArea : ℝ := (6-Real.sqrt 6)/12
noncomputable def markerVolume : ℝ := 21041445101/80886863266578432
noncomputable def deletedBound : ℝ := 166728283487/269622877555261440
noncomputable def blockVolume := baseArea^5+markerVolume-baseArea*deletedBound

/-- Rational isolation of the effective two-dimensional area. The two rational
volume inputs come from the separately checked simplex integrals. -/
theorem effective_area_bounds :
    (29587786869/100000000000:ℝ)^5 < blockVolume ∧
    blockVolume < (29587786871/100000000000:ℝ)^5 := by
  let l : ℝ := 2449489742783178/1000000000000000
  let u : ℝ := 2449489742783179/1000000000000000
  have lsq : l^2 < 6 := by norm_num [l]
  have usq : 6 < u^2 := by norm_num [u]
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have lower : l ≤ Real.sqrt 6 := by
    by_contra! h
    have p := pow_le_pow_left₀ (Real.sqrt_nonneg 6) h.le 2
    linarith
  have upper : Real.sqrt 6 ≤ u := by
    by_contra! h
    have p := pow_le_pow_left₀ (show 0 ≤ u by norm_num [u]) h.le 2
    linarith
  have alo : (6-u)/12 ≤ baseArea :=
    div_le_div_of_nonneg_right (sub_le_sub_left upper 6) (by norm_num)
  have ahi : baseArea ≤ (6-l)/12 :=
    div_le_div_of_nonneg_right (sub_le_sub_left lower 6) (by norm_num)
  have pos : 0 ≤ (6-u)/12 := by norm_num [u]
  have powlo := pow_le_pow_left₀ pos alo 5
  have powhi := pow_le_pow_left₀ (pos.trans alo) ahi 5
  have dpos : 0 ≤ deletedBound := by norm_num [deletedBound]
  have mlo := mul_le_mul_of_nonneg_right alo dpos
  have mhi := mul_le_mul_of_nonneg_right ahi dpos
  unfold blockVolume
  norm_num [l,u,markerVolume,deletedBound] at powlo powhi mlo mhi ⊢
  constructor <;> linarith only [powlo,powhi,mlo,mhi]

end Erdos142TorusProduct
