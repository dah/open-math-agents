import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142Torus

/-- Both torus coordinates are in units of 1/80. The second coordinate is
the integer sheet center plus a real displacement. -/
structure Point where
  t : ℝ
  c : ℤ
  u : ℝ

def ordinate (p : Point) : ℝ := p.c+p.u

structure Shape where
  intercept : ℝ
  slope : ℝ

def level (s : Shape) (p : Point) := s.intercept+s.slope*p.t

structure Low (s : Shape) (p : Point) : Prop where
  center : p.c=30
  start : 0 ≤ p.t
  stop : p.t < 40
  width : |p.u| < 20
  rise : 2*|p.u| < level s p

structure High (s : Shape) (p : Point) : Prop where
  center : p.c=10 ∨ p.c=50
  start : 40 ≤ p.t
  stop : p.t ≤ 70
  width : |p.u| < 10
  fall : 4*|p.u| < 80-2*level s p+80*s.slope
  rise : 4*|p.u| < 2*level s p-80

def Block (s : Shape) (p : Point) : Prop := Low s p ∨ High s p

variable {s : Shape}

private theorem time_range {p : Point} (hp : Block s p) : 0 ≤ p.t ∧ p.t ≤ 70 := by
  rcases hp with h | h
  · exact ⟨h.start, by linarith [h.stop]⟩
  · exact ⟨by linarith [h.start], h.stop⟩

private def residue (x y z : Point) (j : ℤ) := 80*j-(x.c+z.c-2*y.c)

private theorem displacement {x y z : Point} {j : ℤ}
    (eq : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) :
    x.u+z.u-2*y.u=((residue x y z j : ℤ) : ℝ) := by
  unfold ordinate at eq
  unfold residue
  push_cast
  linarith

private theorem window {x y z : Point} {j d : ℤ}
    (eq : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ))
    (bound : |x.u|+|z.u|+2*|y.u| < (d : ℝ)) :
    -d < residue x y z j ∧ residue x y z j < d := by
  have ux := abs_le.mp (le_refl |x.u|)
  have uz := abs_le.mp (le_refl |z.u|)
  have uy := abs_le.mp (le_refl |y.u|)
  have hr := displacement eq
  have below : -(d : ℝ) < (residue x y z j : ℝ) := by linarith
  have above : (residue x y z j : ℝ) < (d : ℝ) := by linarith
  exact_mod_cast And.intro below above

private theorem level_up {x y z : Point} (s : Shape) (up : 2*y.t=x.t+z.t+80) :
    level s x+level s z-2*level s y = -(80*s.slope) := by
  calc
    _ = s.slope*(x.t+z.t-2*y.t) := by unfold level; ring
    _ = _ := by rw [show x.t+z.t-2*y.t=(-80) by linarith]; ring

private theorem mixed {x y z : Point} (hx : Low s x) (hy : High s y) (hz : High s z)
    (up : 2*y.t=x.t+z.t+80) {j : ℤ}
    (eq : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) : False := by
  have h := window (d := 20) eq (by
    push_cast
    linarith [hx.rise,hz.rise,hy.fall,level_up s up])
  unfold residue at h
  have xc := hx.center
  rcases hy.center with yc | yc <;> rcases hz.center with zc | zc <;> omega

/-- No modular midpoint wraps upwards in the first coordinate. -/
theorem no_upward {x y z : Point} (hx : Block s x) (hy : Block s y) (hz : Block s z)
    {j : ℤ} (eq : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) :
    2*y.t ≠ x.t+z.t+80 := by
  intro up
  rcases hy with yl | yh
  · linarith [yl.stop,(time_range hx).1,(time_range hz).1]
  rcases hx with xl | xh <;> rcases hz with zl | zh
  · have h := window (d := 40) eq (by
      push_cast
      linarith [xl.rise,zl.rise,yh.fall,level_up s up])
    unfold residue at h
    have xc := xl.center
    have zc := zl.center
    rcases yh.center with yc | yc <;> omega
  · exact mixed xl yh zh up eq
  · exact mixed zl yh xh (by linarith) (by rwa [add_comm (ordinate z)])
  · linarith [xh.start,zh.start,yh.stop]

/-- On a single band, a modular midpoint is an ordinary midpoint of
the transverse displacements, and both endpoints lie on the same sheet. -/
theorem same_band {x y z : Point}
    (band : (Low s x ∧ Low s y ∧ Low s z) ∨ (High s x ∧ High s y ∧ High s z))
    {j : ℤ} (eq : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) :
    x.c=z.c ∧ x.u+z.u=2*y.u := by
  have hv := displacement eq
  suffices done : x.c=z.c ∧ residue x y z j=0 by
    rw [done.2, Int.cast_zero] at hv
    exact ⟨done.1, by linarith⟩
  rcases band with ⟨xl,yl,zl⟩ | ⟨xh,yh,zh⟩
  · have h := window (d := 80) eq (by push_cast; linarith [xl.width,yl.width,zl.width])
    simp only [residue] at h ⊢
    have xc := xl.center
    have yc := yl.center
    have zc := zl.center
    omega
  · have h := window (d := 40) eq (by push_cast; linarith [xh.width,yh.width,zh.width])
    simp only [residue] at h ⊢
    rcases xh.center with xc | xc <;> rcases yh.center with yc | yc <;>
      rcases zh.center with zc | zc <;> omega

def Separated (s : Shape) (e : ℝ) (p : Point) : Prop := Low s p ∨ (High s p ∧ 40+e ≤ p.t)

private theorem inside {e : ℝ} {p : Point} (h : Separated s e p) : Block s p :=
  h.imp id And.left

private theorem bounds {p : Point} (hp : Block s p) :
    0 ≤ ordinate p ∧ ordinate p ≤ 80 ∧ p.u^2 ≤ 400 := by
  have aux {v : ℝ} (h : |v| ≤ 20) : v^2 ≤ 400 := by
    obtain ⟨l,r⟩ := abs_le.mp h
    nlinarith [mul_nonneg (show 0 ≤ 20+v by linarith) (show 0 ≤ 20-v by linarith)]
  unfold ordinate
  rcases hp with l | h
  · rw [l.center]
    push_cast
    have ⟨a,b⟩ := abs_lt.mp l.width
    exact ⟨by linarith,by linarith,aux l.width.le⟩
  · have ⟨a,b⟩ := abs_lt.mp h.width
    rcases h.center with c | c <;> rw [c] <;> push_cast <;>
      exact ⟨by linarith, by linarith, aux (by linarith [h.width])⟩

private theorem square_bound {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 80)
    (b0 : 0 ≤ b) (b1 : b ≤ 80) : (a-b)^2 ≤ 6400 := by
  nlinarith [mul_nonneg (show 0 ≤ 80-(a-b) by linarith) (show 0 ≤ 80+(a-b) by linarith)]

private theorem close_band {e : ℝ} {x y z : Point} (hx : Separated s e x)
    (hy : Separated s e y) (hz : Separated s e z)
    (time : x.t+z.t=2*y.t) (near : |x.t-z.t| < e) :
    (Low s x ∧ Low s y ∧ Low s z) ∨ (High s x ∧ High s y ∧ High s z) := by
  obtain ⟨a,b⟩ := abs_lt.mp near
  rcases hx with xl | ⟨xh,xg⟩ <;> rcases hz with zl | ⟨zh,zg⟩
  · rcases hy with yl | ⟨yh,_⟩
    · exact Or.inl ⟨xl,yl,zl⟩
    · linarith [xl.stop,zl.stop,yh.start]
  · linarith [xl.stop]
  · linarith [zl.stop]
  · rcases hy with yl | ⟨yh,_⟩
    · linarith [xh.start,zh.start,yl.stop]
    · exact Or.inr ⟨xh,yh,zh⟩

def height (K : ℝ) (p : Point) := K*p.t^2+2*p.u^2

/-- The pointwise strong midpoint inequality on the entire trimmed block.
Choosing e=80ε and K=12/ε² satisfies the numerical hypotheses. -/
theorem midpoint_height {x y z : Point} {e K : ℝ} (he : 0 < e) (emax : e ≤ 20)
    (hK : 2 ≤ K) (cost : 32000 ≤ K*e^2)
    (hx : Separated s e x) (hy : Separated s e y) (hz : Separated s e z) {i j : ℤ}
    (ht : x.t+z.t-2*y.t=80*(i : ℝ))
    (ha : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) :
    (x.t-z.t)^2+(ordinate x-ordinate z)^2 ≤ height K x+height K z-2*height K y := by
  have xt := time_range (inside hx)
  have yt := time_range (inside hy)
  have zt := time_range (inside hz)
  have xa := bounds (inside hx)
  have ya := bounds (inside hy)
  have za := bounds (inside hz)
  have split : height K x+height K z-2*height K y =
      K*(x.t^2+z.t^2-2*y.t^2)+2*(x.u^2+z.u^2-2*y.u^2) := by unfold height; ring
  rw [split]
  have far (htime : e^2 ≤ 2*(x.t^2+z.t^2-2*y.t^2)) :
      (x.t-z.t)^2+(ordinate x-ordinate z)^2 ≤
      K*(x.t^2+z.t^2-2*y.t^2)+2*(x.u^2+z.u^2-2*y.u^2) := by
    have gap := mul_le_mul_of_nonneg_left htime (by linarith : 0 ≤ K)
    have a := square_bound xt.1 (by linarith [xt.2]) zt.1 (by linarith [zt.2])
    have b := square_bound xa.1 xa.2.1 za.1 za.2.1
    nlinarith [ya.2.2,sq_nonneg x.u,sq_nonneg z.u]
  by_cases flat : i=0
  · rw [flat,Int.cast_zero,mul_zero] at ht
    have time : x.t+z.t=2*y.t := by linarith
    have tide : x.t^2+z.t^2-2*y.t^2=(x.t-z.t)^2/2 := by
      rw [show y.t=(x.t+z.t)/2 by linarith]; ring
    by_cases near : |x.t-z.t| < e
    · obtain ⟨sheets,dev⟩ := same_band (close_band hx hy hz time near) ha
      have ds : ordinate x-ordinate z=x.u-z.u := by unfold ordinate; rw [sheets]; ring
      have de : x.u^2+z.u^2-2*y.u^2=(x.u-z.u)^2/2 := by
        rw [show y.u=(x.u+z.u)/2 by linarith]; ring
      rw [tide,de,ds]
      nlinarith [mul_nonneg (show 0 ≤ K-2 by linarith) (sq_nonneg (x.t-z.t))]
    · apply far
      have s := mul_self_le_mul_self he.le (le_of_not_gt near)
      have dist : e^2 ≤ (x.t-z.t)^2 := by simpa only [← pow_two,sq_abs] using s
      linarith
  · have i_bound_real : (-2 : ℝ) < (i : ℝ) := by linarith [xt.1,zt.1,yt.2]
    have i_bound : (-2 : ℤ) < i := by exact_mod_cast i_bound_real
    have not_up : i ≠ -1 := by
      intro hi
      rw [hi] at ht
      push_cast at ht
      exact no_upward (inside hx) (inside hy) (inside hz) ha (by linarith)
    have pos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
    have sum80 : 2*y.t+80 ≤ x.t+z.t := by linarith
    have sq := mul_self_le_mul_self (by linarith [yt.1] : 0 ≤ 2*y.t+80) sum80
    have e2 := mul_self_le_mul_self he.le emax
    apply far
    nlinarith [sq_nonneg (x.t-z.t),yt.1]

private noncomputable def bend (e t : ℝ) := t+max 0 (t-(40+e/2))

private theorem bend_convex {e a b c : ℝ} (mid : 2*b ≤ a+c) :
    a+c-2*b ≤ bend e a+bend e c-2*bend e b := by
  unfold bend
  rcases le_total (b-(40+e/2)) 0 with low | high
  · rw [max_eq_left low]
    linarith [le_max_left 0 (a-(40+e/2)),le_max_left 0 (c-(40+e/2))]
  · rw [max_eq_right high]
    linarith [le_max_right 0 (a-(40+e/2)),le_max_right 0 (c-(40+e/2))]

private theorem bend_cross {e a b c : ℝ} (he : 0 < e) (lo : a < 40)
    (hi : 40+e ≤ c) (mid : a+c=2*b) :
    e ≤ 2*(bend e a+bend e c-2*bend e b) := by
  unfold bend
  rw [max_eq_left (by linarith : a-(40+e/2) ≤ 0),
    max_eq_right (by linarith : 0 ≤ c-(40+e/2))]
  rcases le_total (b-(40+e/2)) 0 with low | high
  · rw [max_eq_left low]; linarith
  · rw [max_eq_right high]; linarith

noncomputable def linearGapHeight (K e : ℝ) (p : Point) := 2*p.t^2+2*p.u^2+K*bend e p.t

theorem linear_height_range {p : Point} {e K : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K)
    (hp : Separated s e p) : 0 ≤ linearGapHeight K e p ∧
    linearGapHeight K e p ≤ 10600+140*K := by
  have time := time_range (inside hp)
  have disp := (bounds (inside hp)).2.2
  have hinge : max 0 (p.t-(40+e/2)) ≤ 70 :=
    max_le (by norm_num) (by linarith)
  have h0 : 0 ≤ bend e p.t := add_nonneg time.1 (le_max_left ..)
  have h1 : bend e p.t ≤ 140 := by unfold bend; linarith
  unfold linearGapHeight
  constructor
  · linarith [sq_nonneg p.t,sq_nonneg p.u,mul_nonneg hK h0]
  · nlinarith [mul_nonneg (show 0 ≤ 70-p.t by linarith) (show 0 ≤ 70+p.t by linarith),
      mul_le_mul_of_nonneg_left h1 hK]

/-- A convex piecewise-linear penalty gives height range O(1/ε).
Choose e=80ε and K=640/ε, then divide scaled heights by 80². -/
theorem linear_gap_height {x y z : Point} {e K : ℝ} (he : 0 < e) (emax : e ≤ 20)
    (hK : 0 ≤ K) (cost : 32000 ≤ K*e)
    (hx : Separated s e x) (hy : Separated s e y) (hz : Separated s e z) {i j : ℤ}
    (ht : x.t+z.t-2*y.t=80*(i : ℝ))
    (ha : ordinate x+ordinate z-2*ordinate y=80*(j : ℝ)) :
    (x.t-z.t)^2+(ordinate x-ordinate z)^2 ≤
      linearGapHeight K e x+linearGapHeight K e z-2*linearGapHeight K e y := by
  have xt := time_range (inside hx)
  have yt := time_range (inside hy)
  have zt := time_range (inside hz)
  have xa := bounds (inside hx)
  have ya := bounds (inside hy)
  have za := bounds (inside hz)
  have ni : i ≠ -1 := by
    rintro rfl
    push_cast at ht
    exact no_upward (inside hx) (inside hy) (inside hz) ha (by linarith)
  have ir : (-2 : ℝ) < (i : ℝ) := by linarith [xt.1,zt.1,yt.2]
  have ii : (-2 : ℤ) < i := by exact_mod_cast ir
  have nonneg : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ i by omega)
  have mid : 2*y.t ≤ x.t+z.t := by linarith
  have convex := bend_convex (e := e) mid
  let g := bend e x.t+bend e z.t-2*bend e y.t
  have eq : linearGapHeight K e x+linearGapHeight K e z-2*linearGapHeight K e y =
      2*(x.t^2+z.t^2-2*y.t^2)+2*(x.u^2+z.u^2-2*y.u^2)+K*g := by
    unfold linearGapHeight g; ring
  rw [eq]
  have large (gap : e ≤ 2*g) :
      (x.t-z.t)^2+(ordinate x-ordinate z)^2 ≤
      2*(x.t^2+z.t^2-2*y.t^2)+2*(x.u^2+z.u^2-2*y.u^2)+K*g := by
    have pay := mul_le_mul_of_nonneg_left gap hK
    have sq := mul_self_le_mul_self (by linarith [yt.1] : 0 ≤ 2*y.t) mid
    have a := square_bound xt.1 (by linarith [xt.2]) zt.1 (by linarith [zt.2])
    have b := square_bound xa.1 xa.2.1 za.1 za.2.1
    nlinarith [sq_nonneg (x.t-z.t),sq_nonneg x.u,sq_nonneg z.u,ya.2.2]
  by_cases iz : i=0
  · have flat : x.t+z.t=2*y.t := by rw [iz,Int.cast_zero,mul_zero] at ht; linarith
    by_cases band : (Low s x ∧ Low s y ∧ Low s z) ∨ (High s x ∧ High s y ∧ High s z)
    · obtain ⟨cs,ds⟩ := same_band band ha
      have au : ordinate x-ordinate z=x.u-z.u := by unfold ordinate; rw [cs]; ring
      have pay : 0 ≤ K*g := mul_nonneg hK (by dsimp [g]; linarith)
      rw [au,show y.t=(x.t+z.t)/2 by linarith,show y.u=(x.u+z.u)/2 by linarith]
      nlinarith
    · apply large
      rcases hx with xl | ⟨xh,xg⟩ <;> rcases hz with zl | ⟨zh,zg⟩
      · rcases hy with yl | ⟨yh,_⟩
        · exact (band (Or.inl ⟨xl,yl,zl⟩)).elim
        · linarith [xl.stop,zl.stop,yh.start]
      · exact bend_cross he xl.stop zg flat
      · simpa [g,add_comm] using bend_cross he zl.stop xg (show z.t+x.t=2*y.t by linarith)
      · rcases hy with yl | ⟨yh,_⟩
        · linarith [xh.start,zh.start,yl.stop]
        · exact (band (Or.inr ⟨xh,yh,zh⟩)).elim
  · have pos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
    apply large
    dsimp [g]
    linarith

/-- The low-band rectangle with its missing triangle, and the high-band
rectangle with its two missing triangles, give this area as a function of slope. -/
noncomputable def blockArea (v : ℝ) := 1/2-v/12-1/(8*v)

theorem area_from_triangles {v : ℝ} (hv : 0 < v) :
    (1/4-v/18)+(1/6-1/(16*v)-(1/2-v/3)^2/(4*v))=blockArea v := by
  unfold blockArea
  field_simp
  ring

/-- The squared-error identity verifies the optimizing slope. -/
theorem area_optimized {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (root : w^2=3/2) :
    blockArea v ≤ blockArea w ∧ blockArea w=1/2-w/6 ∧ 7/24 < blockArea w := by
  have eval : blockArea w=1/2-w/6 := by
    unfold blockArea
    field_simp
    nlinarith
  have diff : (blockArea w-blockArea v)*(12*v)=(v-w)^2 := by
    rw [eval]
    unfold blockArea
    field_simp
    nlinarith [root]
  have opt : blockArea v ≤ blockArea w := by
    by_contra! bad
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr bad) (show 0 < 12*v by linarith)
    nlinarith [sq_nonneg (v-w)]
  refine ⟨opt,eval,?_⟩
  rw [eval]
  by_contra! small
  have non := mul_nonneg (show 0 ≤ w-5/4 by linarith) (show 0 ≤ w+5/4 by linarith)
  nlinarith

end Erdos142Torus
