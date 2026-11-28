import TorusPacking
import Mathlib.NumberTheory.PrimesCongruentOne

namespace Erdos142Integer

open Erdos142Packing

/-- An unconditional, all-integer lower bound for the ordinary Roth number.
Optimizing the two free parameters yields a strict improvement on the
7/24 exponent constant using only the displayed arithmetic inequality. -/
theorem roth_lower (d m N : ℕ) (hm : 0 < m) (hN : 0 < N) (scale : N ≤ (m^2)^d) :
    N*117^d ≤ (700000*d*m^2+1)*400^d*rothNumberNat N := by
  obtain ⟨p,prime,large,cong⟩ := Nat.exists_prime_gt_modEq_one (k:=600) (12001+N+8*m) (by decide)
  let : Fact p.Prime := ⟨prime⟩
  let L := p/600
  have rem : p%600=1 := cong
  have hd := Nat.mod_add_div p 600
  have hp : p=600*L+1 := by dsimp [L]; omega
  have Lbig : 20 ≤ L := by omega
  let q := p/(4*m)
  have pos : 0 < 4*m := by omega
  have hq : 0 < q := Nat.div_pos (by omega) pos
  have qlo : q*(4*m) ≤ p := Nat.div_mul_le_self p (4*m)
  have qhi : p < (q+1)*(4*m) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self q)
  have mq : m ≤ m*q := by simpa using Nat.mul_le_mul_left m hq
  have wide : p ≤ 8*m*q := by nlinarith
  have narrow : m*(2*q+1) ≤ p := by nlinarith
  have room : (N-1)*((2*q+1)^2)^d < (p^2)^d := calc
    _ < (m^2)^d*((2*q+1)^2)^d := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = ((m*(2*q+1))^2)^d := by simp only [mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left narrow 2) d
  let bins := 700000*d*m^2+1
  have span : 168053*d*p^2 < 16*bins*q^2 := calc
    _ ≤ 168053*d*(8*m*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wide 2)
    _ < _ := by
      dsimp [bins]
      have nz : 0 < 16*q^2 := by positivity
      nlinarith [Nat.mul_le_mul_right (d*m^2*q^2) (show 10755392 ≤ 11200000 by decide)]
  have projected := certified_roth_lower L d N bins q hp hq (by omega) span room
  have density : 117*p^2 ≤ 400*(105320*L^2) := by
    rw [hp]
    nlinarith [Nat.mul_le_mul_right L Lbig]
  have times :
      N*117^d*(p^2)^d ≤ (bins*400^d*rothNumberNat N)*(p^2)^d := calc
    _ = N*(117*p^2)^d := by simp only [mul_pow]; ring
    _ ≤ N*(400*(105320*L^2))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left density d)
    _ = 400^d*(N*(105320*L^2)^d) := by rw [mul_pow]; ring
    _ ≤ 400^d*(bins*((p^2)^d*rothNumberNat N)) := Nat.mul_le_mul_left _ projected
    _ = _ := by ring
  have pn : 0 < (p^2)^d := pow_pos (pow_pos prime.pos 2) d
  exact (Nat.mul_le_mul_right_iff pn).mp times

end Erdos142Integer
