import TorusBlock

namespace Erdos142Torus

private noncomputable def energy (t u : ℝ) : ℝ := 8*t^2+(t-1/2)^2*u^2

/-- A bounded height on the untrimmed block. -/
noncomputable def weightedHeight (p : Point) : ℝ := energy (p.t/80) (p.u/80)

private theorem square_cap {a c : ℝ} (lo : -c ≤ a) (hi : a ≤ c) : a^2 ≤ c^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ c+a by linarith)]

private theorem normalized {s : Shape} {p : Point} (hp : Block s p) :
    (0 ≤ p.t/80 ∧ p.t/80 ≤ 1) ∧ (0 ≤ ordinate p/80 ∧ ordinate p/80 ≤ 1) ∧
    (p.u/80)^2 ≤ 1/16 := by
  have t := time_range hp
  have a := bounds hp
  refine ⟨⟨by linarith [t.1],by linarith [t.2]⟩,
    ⟨by linarith [a.1],by linarith [a.2.1]⟩,?_⟩
  nlinarith only [a.2.2]

theorem weighted_height_range {s : Shape} {p : Point} (hp : Block s p) :
    0 ≤ weightedHeight p ∧ weightedHeight p ≤ 9 := by
  obtain ⟨⟨l,h⟩,_,u⟩ := normalized hp
  have t2 := square_cap (a := p.t/80) (c := 1) (by linarith) h
  have w2 := square_cap (a := p.t/80-1/2) (c := 1/2) (by linarith) (by linarith)
  have prod := mul_le_mul u w2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)
  unfold weightedHeight energy
  constructor
  · positivity
  · nlinarith only [prod,t2]

private theorem one_sheet (m n h b : ℝ) (hn : n^2 ≤ 1/16) :
    (2*h)^2+(m-h)^2*(2*b)^2 ≤ 8*(energy (1/2+m-h) (n-b)+
      energy (1/2+m+h) (n+b)-2*energy (1/2+m) n) := by
  have formula : energy (1/2+m-h) (n-b)+energy (1/2+m+h) (n+b)-2*energy (1/2+m) n =
      (m*b+4*n*h)^2+m^2*b^2+(16-14*n^2)*h^2+2*h^2*b^2 := by unfold energy; ring
  rw [formula]
  have ht := mul_le_mul_of_nonneg_right (show 1 ≤ 16-14*n^2 by linarith) (sq_nonneg h)
  nlinarith only [ht,sq_nonneg (m*b+4*n*h),sq_nonneg ((m+h)*b),sq_nonneg (h*b),sq_nonneg h]

private theorem crossing {x y z a b c v : ℝ} (mid : x+z=2*y)
    (split : (x ≤ 1/2 ∧ 1/2 ≤ z) ∨ (z ≤ 1/2 ∧ 1/2 ≤ x))
    (uy : b^2 ≤ 1/16) (dist : v^2 ≤ 1) :
    (x-z)^2+(x-1/2)^2*v^2 ≤ 8*(energy x a+energy z c-2*energy y b) := by
  have cap : (x-1/2)^2 ≤ (x-z)^2 ∧ (y-1/2)^2 ≤ ((x-z)/2)^2 := by
    rcases split with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · have p := square_cap (a := x-1/2) (c := z-x) (by linarith) (by linarith)
      have q := square_cap (a := y-1/2) (c := (z-x)/2) (by linarith) (by linarith)
      constructor <;> nlinarith only [p,q]
    · exact ⟨square_cap (by linarith) (by linarith),square_cap (by linarith) (by linarith)⟩
  have pay := mul_le_mul_of_nonneg_left uy (sq_nonneg (y-1/2))
  have dx := mul_le_mul_of_nonneg_left dist (sq_nonneg (x-1/2))
  have time : x^2+z^2-2*y^2=(x-z)^2/2 := by rw [show y=(x+z)/2 by linarith]; ring
  unfold energy
  nlinarith only [pay,dx,time,cap.1,cap.2,sq_nonneg ((x-1/2)*a),
    sq_nonneg ((z-1/2)*c),sq_nonneg (x-z)]

private theorem wrapped {x y z a b c v : ℝ}
    (yb : 0 ≤ y ∧ y ≤ 1) (xb : 0 ≤ x ∧ x ≤ 1) (zb : 0 ≤ z ∧ z ≤ 1)
    (wrap : 2*y+1 ≤ x+z) (uy : b^2 ≤ 1/16) (dist : v^2 ≤ 1) :
    (x-z)^2+(x-1/2)^2*v^2 ≤ 8*(energy x a+energy z c-2*energy y b) := by
  have time := mul_self_le_mul_self (show 0 ≤ 2*y+1 by linarith [yb.1]) wrap
  have tw : 1/2 ≤ x^2+z^2-2*y^2 := by nlinarith only [time,yb.1,sq_nonneg (x-z)]
  have wy := square_cap (a := y-1/2) (c := 1/2) (by linarith [yb.1]) (by linarith [yb.2])
  have wx := square_cap (a := x-1/2) (c := 1/2) (by linarith [xb.1]) (by linarith [xb.2])
  have d := square_cap (a := x-z) (c := 1) (by linarith [xb.1,zb.2]) (by linarith [xb.2,zb.1])
  have pay := mul_le_mul_of_nonneg_left uy (sq_nonneg (y-1/2))
  have dx := mul_le_mul_of_nonneg_left dist (sq_nonneg (x-1/2))
  unfold energy
  nlinarith only [pay,dx,tw,wy,wx,d,sq_nonneg ((x-1/2)*a),sq_nonneg ((z-1/2)*c)]

/-- The weight may vanish on the switching line. Everywhere else its logarithm
is integrable, which permits an ellipsoid projection on products of the block. -/
theorem weighted_midpoint {s : Shape} {x y z : Point}
    (hx : Block s x) (hy : Block s y) (hz : Block s z) {i j : ℤ}
    (ht : x.t+z.t-2*y.t=80*(i:ℝ))
    (ha : ordinate x+ordinate z-2*ordinate y=80*(j:ℝ)) :
    (x.t/80-z.t/80)^2+(x.t/80-1/2)^2*(ordinate x/80-ordinate z/80)^2 ≤
    8*(weightedHeight x+weightedHeight z-2*weightedHeight y) := by
  obtain ⟨xt,xa,_⟩ := normalized hx
  obtain ⟨yt,_,yu⟩ := normalized hy
  obtain ⟨zt,za,_⟩ := normalized hz
  have dist := square_cap (a := ordinate x/80-ordinate z/80) (c := 1)
    (by linarith [xa.1,za.2]) (by linarith [xa.2,za.1])
  unfold weightedHeight
  by_cases flat : i=0
  · rw [flat,Int.cast_zero,mul_zero] at ht
    have mt : x.t/80+z.t/80=2*(y.t/80) := by linarith
    by_cases band : (Low s x ∧ Low s y ∧ Low s z) ∨ (High s x ∧ High s y ∧ High s z)
    · obtain ⟨centers,mid⟩ := same_band band ha
      have dev : ordinate x/80-ordinate z/80=(x.u-z.u)/80 := by
        unfold ordinate; rw [centers]; ring
      rw [dev]
      have h := one_sheet (y.t/80-1/2) (y.u/80) ((z.t-x.t)/160) ((z.u-x.u)/160) yu
      rw [show y.t=(x.t+z.t)/2 by linarith,show y.u=(x.u+z.u)/2 by linarith] at h ⊢
      unfold energy at h ⊢
      linarith only [h]
    · apply crossing mt _ yu (by simpa using dist)
      rcases hx with xl | xh <;> rcases hz with zl | zh
      · rcases hy with yl | yh
        · exact (band (Or.inl ⟨xl,yl,zl⟩)).elim
        · linarith [xl.stop,zl.stop,yh.start]
      · exact Or.inl ⟨by linarith [xl.stop],by linarith [zh.start]⟩
      · exact Or.inr ⟨by linarith [zl.stop],by linarith [xh.start]⟩
      · rcases hy with yl | yh
        · linarith [xh.start,zh.start,yl.stop]
        · exact (band (Or.inr ⟨xh,yh,zh⟩)).elim
  · have ni : i ≠ -1 := by
      rintro rfl
      push_cast at ht
      exact no_upward hx hy hz ha (by linarith)
    have ir : (-2:ℝ) < (i:ℝ) := by linarith [(time_range hx).1,(time_range hz).1,(time_range hy).2]
    have ii : (-2:ℤ) < i := by exact_mod_cast ir
    have pos : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
    exact wrapped yt xt zt (by linarith) yu (by simpa using dist)

end Erdos142Torus
