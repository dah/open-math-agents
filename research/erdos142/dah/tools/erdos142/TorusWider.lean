import TorusProduct

namespace Erdos142TorusWider

open Erdos142Torus

/-- The whole doubled image of the high band has a canonical high lift. -/
theorem high_lift {v h d : ℝ} (h0 : 0 < h) (h1 : h < 2/3)
    (cap : |d| < 1/4) (fall : 2*|d| < v*h) (rise : 2*|d| < v*(1-h)) :
    High ⟨80*(1/2-v/3),v⟩ ⟨80*(5/6-h/2),10,40*d⟩ := by
  have mag : |40*d| = 40*|d| := by rw [abs_mul]; norm_num
  constructor
  · exact Or.inl rfl
  · dsimp; linarith
  · dsimp; linarith
  · dsimp; rw [mag]; linarith
  · dsimp [level]; rw [mag]; nlinarith only [fall]
  · dsimp [level]; rw [mag]; nlinarith only [rise]

/-- Every ordinary pair about a high midpoint has exact additive time deficits. -/
theorem high_deficits {s : Shape} {x y z : Point} {i j : ℤ}
    (hx : Block s x) (hy : High s y) (hz : Block s z)
    (ht : x.t+z.t-2*y.t=80*(i:ℝ))
    (ha : ordinate x+ordinate z-2*ordinate y=80*(j:ℝ)) :
    (200/3-x.t)+(200/3-z.t)=2*(200/3-y.t) := by
  have ni : i ≠ -1 := by
    rintro rfl
    push_cast at ht
    exact no_upward hx (Or.inr hy) hz ha (by linarith)
  have bounds : (-2:ℝ) < (i:ℝ) ∧ (i:ℝ) < 1 := by
    constructor <;> linarith [(time_range hx).1,(time_range hx).2,
      (time_range hz).1,(time_range hz).2,hy.start,hy.stop]
  have ints : (-2:ℤ) < i ∧ i < 1 := by exact_mod_cast bounds
  rw [show i=0 by omega,Int.cast_zero,mul_zero] at ht
  linarith

private theorem strict_stop {v : ℝ} {x : Point} (vp : 0 < v)
    (hx : Block ⟨80*(1/2-v/3),v⟩ x) : x.t < 200/3 := by
  rcases hx with low | high
  · linarith [low.stop]
  · have e := high.fall
    dsimp [level] at e
    by_contra! large
    have p := mul_nonneg vp.le (sub_nonneg.mpr large)
    nlinarith [abs_nonneg x.u]

private theorem low_time {v hy hz : ℝ} {x : Point} {i : ℤ} (vp : 0 < v)
    (yr : 1/9 < hy ∧ hy < 5/9) (zr : 1/9 < hz ∧ hz < 5/9)
    (hx : Block ⟨80*(1/2-v/3),v⟩ x)
    (ht : x.t/80-(1/3-hy+hz/2)=(i:ℝ)) :
    Low ⟨80*(1/2-v/3),v⟩ x ∧ x.t=80*(1/3-hy+hz/2) := by
  have im : (-1:ℝ) < (i:ℝ) ∧ (i:ℝ) < 1 := by
    constructor <;> linarith [yr.1,yr.2,zr.1,zr.2,(time_range hx).1,strict_stop vp hx]
  have ii : (-1:ℤ) < i ∧ i < 1 := by exact_mod_cast im
  rw [show i=0 by omega,Int.cast_zero] at ht
  refine ⟨hx.resolve_right (fun h => ?_),by linarith⟩
  linarith [h.start,yr.1,zr.2]

/-- Extrapolating from the lower inverse sheet forces growth of the lower edge distance. -/
theorem lower_growth {v hy hz dy dz : ℝ} {x : Point} {i j : ℤ} (vp : 0 < v)
    (yr : 1/9 < hy ∧ hy < 5/9) (zr : 1/9 < hz ∧ hz < 5/9)
    (wy : |dy| < 1/4) (wz : |dz| < 1/4) (hx : Block ⟨80*(1/2-v/3),v⟩ x)
    (ht : x.t/80-(1/3-hy+hz/2)=(i:ℝ))
    (ha : ordinate x/80-(1/8+dy-dz/2)=(j:ℝ)) :
    2*(hy/2-dy/v) < hz/2-dz/v := by
  obtain ⟨low,xt⟩ := low_time vp yr zr hx ht
  have xy := abs_lt.mp low.width
  have yd := abs_lt.mp wy
  have zd := abs_lt.mp wz
  have ord : ordinate x=30+x.u := by unfold ordinate; rw [low.center]; norm_num
  rw [ord] at ha
  have jm : (-1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := by
    constructor <;> linarith [xy.1,xy.2,yd.1,yd.2,zd.1,zd.2]
  have jj : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast jm
  rw [show j=0 by omega,Int.cast_zero] at ha
  have e := low.rise
  dsimp [level] at e
  rw [xt] at e
  apply (mul_lt_mul_iff_of_pos_right vp).mp
  field_simp
  nlinarith [neg_le_abs x.u]

/-- The other low inverse sheet forces growth of the complementary edge distance. -/
theorem upper_growth {v hy hz dy dz : ℝ} {x : Point} {i j : ℤ} (vp : 0 < v)
    (yr : 1/9 < hy ∧ hy < 5/9) (zr : 1/9 < hz ∧ hz < 5/9)
    (wy : |dy| < 1/4) (wz : |dz| < 1/4) (hx : Block ⟨80*(1/2-v/3),v⟩ x)
    (ht : x.t/80-(1/3-hy+hz/2)=(i:ℝ))
    (ha : ordinate x/80-(5/8+dy-dz/2)=(j:ℝ)) :
    2*(hy/2+dy/v) < hz/2+dz/v := by
  obtain ⟨low,xt⟩ := low_time vp yr zr hx ht
  have xy := abs_lt.mp low.width
  have yd := abs_lt.mp wy
  have zd := abs_lt.mp wz
  have ord : ordinate x=30+x.u := by unfold ordinate; rw [low.center]; norm_num
  rw [ord] at ha
  have jm : (-1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := by
    constructor <;> linarith [xy.1,xy.2,yd.1,yd.2,zd.1,zd.2]
  have jj : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast jm
  rw [show j=0 by omega,Int.cast_zero] at ha
  have e := low.rise
  dsimp [level] at e
  rw [xt] at e
  apply (mul_lt_mul_iff_of_pos_right vp).mp
  field_simp
  nlinarith [le_abs_self x.u]

end Erdos142TorusWider
