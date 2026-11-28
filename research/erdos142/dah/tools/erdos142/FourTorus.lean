import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142FourTorus

/-- Coordinates are in units of 1/18. The two arcs are centred at 0 and 9. -/
structure Point where
  c : ℤ
  u : ℝ

def radius (p : Point) : ℤ := if p.c=0 then 3 else 2

def Valid (p : Point) := (p.c=0 ∨ p.c=9) ∧ |p.u| < (radius p : ℝ)

def value (p : Point) : ℝ := p.c+p.u

def height (p : Point) : ℝ := p.u^2+36*p.c

private def defect (x y z : Point) (i : ℤ) := 18*i-(x.c+z.c-2*y.c)

private theorem defect_real {x y z : Point} {i : ℤ}
    (h : value x+value z-2*value y=18*(i:ℝ)) :
    (defect x y z i : ℝ) = x.u+z.u-2*y.u := by
  unfold defect value at *
  push_cast
  linarith

private theorem integer_windows {x y z w : Point} {i j : ℤ}
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w)
    (h1 : value x+value z-2*value y=18*(i:ℝ)) (h2 : value y+value w-2*value z=18*(j:ℝ)) :
    let a := defect x y z i
    let b := defect y z w j
    let r := radius x+2*radius y+radius z
    let s := radius y+2*radius z+radius w
    let t := 2*radius x+3*radius y+radius w
    let v := radius x+3*radius z+2*radius w
    (-r<a ∧ a<r) ∧ (-s<b ∧ b<s) ∧ (-t<2*a+b ∧ 2*a+b<t) ∧ (-v<a+2*b ∧ a+2*b<v) := by
  obtain ⟨xl,xr⟩ := abs_lt.mp hx.2
  obtain ⟨yl,yr⟩ := abs_lt.mp hy.2
  obtain ⟨zl,zr⟩ := abs_lt.mp hz.2
  obtain ⟨wl,wr⟩ := abs_lt.mp hw.2
  have d1 := defect_real h1
  have d2 := defect_real h2
  dsimp only
  repeat' constructor
  all_goals
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith

/-- A modular four-term progression either lifts to an ordinary progression
of displacements or its two outer points both occupy the short arc. -/
theorem classify {x y z w : Point} {i j : ℤ}
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w)
    (h1 : value x+value z-2*value y=18*(i:ℝ)) (h2 : value y+value w-2*value z=18*(j:ℝ)) :
    (x.c=z.c ∧ y.c=w.c ∧ x.u+z.u=2*y.u ∧ y.u+w.u=2*z.u) ∨
    (x.c=9 ∧ y.c=0 ∧ z.c=0 ∧ w.c=9) := by
  have win := integer_windows hx hy hz hw h1 h2
  have discrete : (x.c=z.c ∧ y.c=w.c ∧ defect x y z i=0 ∧ defect y z w j=0) ∨
      (x.c=9 ∧ y.c=0 ∧ z.c=0 ∧ w.c=9) := by
    rcases hx.1 with c₀|c₀ <;> rcases hy.1 with c₁|c₁ <;>
      rcases hz.1 with c₂|c₂ <;> rcases hw.1 with c₃|c₃ <;>
      simp [radius,defect,c₀,c₁,c₂,c₃] at win ⊢ <;> omega
  rcases discrete with ⟨p,q,r,s⟩ | other
  · have a := defect_real h1
    have b := defect_real h2
    rw [r,Int.cast_zero] at a
    rw [s,Int.cast_zero] at b
    exact Or.inl ⟨p,q,by linarith,by linarith⟩
  · exact Or.inr other

/-- Overlapping four-point windows exclude the exceptional pattern on five points. -/
theorem five_lift {x y z w v : Point} {i j k : ℤ}
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w) (hv : Valid v)
    (h1 : value x+value z-2*value y=18*(i:ℝ)) (h2 : value y+value w-2*value z=18*(j:ℝ))
    (h3 : value z+value v-2*value w=18*(k:ℝ)) :
    x.c=z.c ∧ y.c=w.c ∧ z.c=v.c ∧
      x.u+z.u=2*y.u ∧ y.u+w.u=2*z.u ∧ z.u+v.u=2*w.u := by
  rcases classify hx hy hz hw h1 h2 with ⟨xz,yw,p,q⟩ | ⟨xc,yc,zc,wc⟩ <;>
    rcases classify hy hz hw hv h2 h3 with ⟨yw',zv,q',r⟩ | ⟨yc',zc',wc',vc'⟩
  · exact ⟨xz,yw,zv,p,q,r⟩
  all_goals omega

private theorem bounded {p : Point} (hp : Valid p) : -3 < p.u ∧ p.u < 3 := by
  have a := abs_lt.mp hp.2
  rcases hp.1 with c|c <;> simp [radius,c] at a <;> constructor <;> linarith

/-- The shell height controls twice the step of any torus four-progression.
The real value 2(y.u-x.u) represents that doubled step modulo the period. -/
theorem four_height {x y z w : Point} {i j : ℤ}
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w)
    (h1 : value x+value z-2*value y=18*(i:ℝ)) (h2 : value y+value w-2*value z=18*(j:ℝ)) :
    (2*(y.u-x.u))^2 ≤ height x+height w-height y-height z := by
  rcases classify hx hy hz hw h1 h2 with ⟨p,q,a,b⟩ | ⟨p,q,r,s⟩
  · have z' : z.u=2*y.u-x.u := by linarith
    have w' : w.u=3*y.u-2*x.u := by linarith
    unfold height
    rw [z',w',p,q]
    linarith only [show (2*(y.u-x.u))^2=x.u^2+(3*y.u-2*x.u)^2-y.u^2-(2*y.u-x.u)^2 by ring]
  · obtain ⟨xa,xb⟩ := bounded hx
    obtain ⟨ya,yb⟩ := bounded hy
    obtain ⟨za,zb⟩ := bounded hz
    unfold height
    rw [p,q,r,s]
    push_cast
    nlinarith [sq_nonneg x.u,sq_nonneg w.u,
      mul_nonneg (show 0 ≤ 3+y.u by linarith) (show 0 ≤ 3-y.u by linarith),
      mul_nonneg (show 0 ≤ 3+z.u by linarith) (show 0 ≤ 3-z.u by linarith),
      mul_nonneg (show 0 ≤ 6-(y.u-x.u) by linarith) (show 0 ≤ 6+(y.u-x.u) by linarith)]

theorem double_step {x y : Point} (hx : Valid x) (hy : Valid y) :
    ∃ j : ℤ, 2*(value y-value x)-2*(y.u-x.u)=18*(j:ℝ) := by
  rcases hx.1 with a|a <;> rcases hy.1 with b|b <;> unfold value <;> rw [a,b] <;> push_cast
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

/-- The three modular progressions 0123, 1357, 2705 in Z/12 balance at
every position, so a strict surplus on the first excludes the other two. -/
theorem six_point_obstruction (a b c d e f : ℝ)
    (first : 0 < a+d-b-c) (second : 0 ≤ b+f-d-e) (third : 0 ≤ c+e-f-a) :
    False := by linarith

/-- Length consequences of the gap, order-three, and six-point obstructions. -/
theorem two_arc_length_bound {l s : ℝ} (long : l ≤ 1/2) (gaps : l+3*s ≤ 1)
    (three : 1/3 < l → l+2*s ≤ 2/3)
    (six : 4/9 < l → l+2*s ≤ 7/12 ∨ l+s ≤ 1/2) : l+s ≤ 5/9 := by
  by_contra! over
  have t := three (by linarith)
  rcases six (by linarith) with left|right <;> linarith

end Erdos142FourTorus
