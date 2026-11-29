import Doubling
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Fin.Basic

namespace Erdos142InterpolatedDoubling

open Finset

private def gridMean (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ t : Fin 360, f ((x+t.val)/360)

private theorem split (x y : ℕ) (t : Fin 360) :
    (x+y+t.val)/360 = (x+t.val)/360 + (y+(t+(Fin.ofNat 360 x)).val)/360 := by
  have ht := t.isLt
  simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  omega

private theorem rotate (f : ℕ → ℕ) (x y : ℕ) :
    (∑ t : Fin 360, f ((y+(t+(Fin.ofNat 360 x)).val)/360)) = gridMean f y := by
  let e := Equiv.addRight (Fin.ofNat 360 x)
  exact Equiv.sum_comp e (fun t : Fin 360 => f ((y+t.val)/360))

private theorem subgrid {f : ℕ → ℕ} (sub : ∀ x y, f (x+y) ≤ f x+f y) (x y : ℕ) :
    gridMean f (x+y) ≤ gridMean f x+gridMean f y := by
  have step (t : Fin 360) : f ((x+y+t.val)/360) ≤
      f ((x+t.val)/360)+f ((y+(t+(Fin.ofNat 360 x)).val)/360) := by
    rw [split]
    exact sub _ _
  have total := Finset.sum_le_sum (s := (univ : Finset (Fin 360))) (fun t _ => step t)
  rw [sum_add_distrib, rotate f x y] at total
  exact total

private theorem gapgrid {f : ℕ → ℕ}
    (pack : ∀ a b h, a ≤ h+1 → b ≤ h+1 → f a+f b ≤ f (a+h+b))
    (x y : ℕ) (order : y ≤ x) :
    gridMean f x+gridMean f y ≤ gridMean f (2*x+y) := by
  have step (t : Fin 360) : f ((x+t.val)/360)+f ((y+(t+(Fin.ofNat 360 (2*x))).val)/360) ≤
      f ((2*x+y+t.val)/360) := by
    let gap := (x+(t+(Fin.ofNat 360 x)).val)/360
    have ht := t.isLt
    have hg := (t+(Fin.ofNat 360 x)).isLt
    have hr := (t+(Fin.ofNat 360 (2*x))).isLt
    have h₁ : (x+t.val)/360 ≤ gap+1 := by dsimp [gap]; omega
    have h₂ : (y+(t+(Fin.ofNat 360 (2*x))).val)/360 ≤ gap+1 := by dsimp [gap]; omega
    have mid := split x x t
    have endpt := split (2*x) y t
    have eqn : (x+t.val)/360+gap+(y+(t+(Fin.ofNat 360 (2*x))).val)/360 =
        (2*x+y+t.val)/360 := by
      dsimp only [gap]
      rw [endpt, show 2*x=x+x by omega, mid]
    rw [← eqn]
    exact pack _ _ _ h₁ h₂
  have total := Finset.sum_le_sum (s := (univ : Finset (Fin 360))) (fun t _ => step t)
  rw [sum_add_distrib, rotate f (2*x) y] at total
  exact total

private theorem whole (f : ℕ → ℕ) (n : ℕ) : gridMean f (360*n) = 360*f n := by
  have eqn (t : Fin 360) : (360*n+t.val)/360 = n := by have := t.isLt; omega
  simp [gridMean, eqn]


set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
private theorem weighted (g : ℕ → ℚ) (mono : Monotone g)
    (cut : ∀ a b, g (a+b) ≤ g a+g b)
    (gap : ∀ a b, b ≤ a → g a+g b ≤ g (2*a+b)) :
    5784*g 360 ≤ 4953*g 720 := by
  linear_combination
    22 * (gap 78 78 (by decide)) +
    24 * (gap 79 79 (by decide)) +
    114 * (gap 80 80 (by decide)) +
    24 * (gap 81 79 (by decide)) +
    94 * (gap 81 81 (by decide)) +
    88 * (gap 84 84 (by decide)) +
    44 * (gap 86 86 (by decide)) +
    212 * (gap 87 87 (by decide)) +
    176 * (gap 88 88 (by decide)) +
    140 * (gap 92 60 (by decide)) +
    72 * (gap 92 63 (by decide)) +
    140 * (gap 92 64 (by decide)) +
    72 * (gap 93 67 (by decide)) +
    140 * (gap 93 68 (by decide)) +
    72 * (gap 93 73 (by decide)) +
    140 * (gap 93 74 (by decide)) +
    88 * (gap 94 72 (by decide)) +
    352 * (cut 184 176) +
    424 * (cut 186 174) +
    88 * (cut 188 172) +
    176 * (cut 192 168) +
    212 * (cut 198 162) +
    228 * (cut 200 160) +
    72 * (cut 202 158) +
    44 * (cut 204 156) +
    140 * (cut 212 148) +
    72 * (cut 214 146) +
    88 * (cut 216 144) +
    140 * (cut 224 136) +
    72 * (cut 226 134) +
    140 * (cut 232 128) +
    72 * (cut 234 126) +
    140 * (cut 240 120) +
    127 * (gap 240 240 (by decide)) +
    24 * (gap 241 237 (by decide)) +
    94 * (gap 243 234 (by decide)) +
    140 * (gap 244 232 (by decide)) +
    72 * (gap 247 226 (by decide)) +
    140 * (gap 248 224 (by decide)) +
    88 * (gap 252 216 (by decide)) +
    72 * (gap 253 214 (by decide)) +
    140 * (gap 254 212 (by decide)) +
    44 * (gap 258 204 (by decide)) +
    72 * (gap 259 202 (by decide)) +
    228 * (gap 260 200 (by decide)) +
    212 * (gap 261 198 (by decide)) +
    176 * (gap 264 192 (by decide)) +
    88 * (cut 266 94) +
    88 * (gap 266 188 (by decide)) +
    424 * (cut 267 93) +
    424 * (gap 267 186 (by decide)) +
    352 * (cut 268 92) +
    352 * (gap 268 184 (by decide)) +
    352 * (cut 272 88) +
    352 * (gap 272 176 (by decide)) +
    424 * (cut 273 87) +
    424 * (gap 273 174 (by decide)) +
    88 * (cut 274 86) +
    88 * (gap 274 172 (by decide)) +
    176 * (cut 276 84) +
    176 * (gap 276 168 (by decide)) +
    212 * (cut 279 81) +
    212 * (gap 279 162 (by decide)) +
    228 * (cut 280 80) +
    228 * (gap 280 160 (by decide)) +
    72 * (cut 281 79) +
    72 * (gap 281 158 (by decide)) +
    44 * (cut 282 78) +
    44 * (gap 282 156 (by decide)) +
    140 * (cut 286 74) +
    140 * (gap 286 148 (by decide)) +
    72 * (cut 287 73) +
    72 * (gap 287 146 (by decide)) +
    88 * (cut 288 72) +
    88 * (gap 288 144 (by decide)) +
    140 * (cut 292 68) +
    140 * (gap 292 136 (by decide)) +
    72 * (cut 293 67) +
    72 * (gap 293 134 (by decide)) +
    140 * (cut 296 64) +
    140 * (gap 296 128 (by decide)) +
    72 * (cut 297 63) +
    72 * (gap 297 126 (by decide)) +
    140 * (cut 300 60) +
    140 * (gap 300 120 (by decide)) +
    24 * (mono (show 719 ≤ 720 by decide))

/-- An all-length lower bound for the ordinary extremal function at double the scale. -/
theorem double_at_every_length {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    1928 * Set.IsAPOfLengthFree.maxCard k n ≤
      1651 * Set.IsAPOfLengthFree.maxCard k (2*n) := by
  let f := Set.IsAPOfLengthFree.maxCard k
  let g (i : ℕ) : ℚ := gridMean f (i*n)
  have hm : Monotone g := by
    intro i j h
    have mo := Erdos142Doubling.mono (k := k) (by omega)
    have m (t : Fin 360) : f ((i*n+t.val)/360) ≤ f ((j*n+t.val)/360) :=
      mo (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))
    change (gridMean f (i*n) : ℚ) ≤ (gridMean f (j*n) : ℚ)
    apply Nat.cast_le.mpr
    exact Finset.sum_le_sum (s := (univ : Finset (Fin 360))) (fun t _ => m t)
  have hs (i j : ℕ) : g (i+j) ≤ g i+g j := by
    dsimp [g]
    rw [Nat.add_mul]
    exact_mod_cast subgrid (Erdos142Doubling.subadd (k := k) (by omega)) (i*n) (j*n)
  have hg (i j : ℕ) (h : j ≤ i) : g i+g j ≤ g (2*i+j) := by
    have pack (a b h' : ℕ) (ha : a ≤ h'+1) (hb : b ≤ h'+1) :
        f a+f b ≤ f (a+h'+b) := by
      exact Erdos142Doubling.gap_pack (k := k) (by omega) a b h' 1 1
        (by simpa using ha) (by simpa using hb) (by omega)
    dsimp [g]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact_mod_cast gapgrid pack (i*n) (j*n) (Nat.mul_le_mul_right _ h)
  have bound := weighted g hm hs hg
  dsimp [g] at bound
  rw [show 720*n = 360*(2*n) by omega, whole, whole] at bound
  push_cast at bound
  have result : (1928:ℚ)*f n ≤ (1651:ℚ)*f (2*n) := by linarith
  exact_mod_cast result

end Erdos142InterpolatedDoubling
