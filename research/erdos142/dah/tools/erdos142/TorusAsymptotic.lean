import TorusIntegerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos142Integer

open Real

noncomputable def decay : ℝ := log (400/117)

theorem decay_pos : 0 < decay := log_pos (by norm_num)

theorem strict_constant : 2*sqrt decay < 2*sqrt (log (24/7)) := by
  have h : decay < log (24/7) := log_lt_log (by norm_num) (by norm_num)
  linarith [Real.sqrt_lt_sqrt decay_pos.le h]

/-- An explicit analytic lower estimate for every N≥2. The constant
2√(log(400/117)) is strictly smaller than 2√(log(24/7)). -/
theorem explicit_lower (N : ℕ) (hN : 2 ≤ N) :
    (N:ℝ) ≤ 2800001*(1+sqrt (log N/decay)) *
      exp (2*sqrt (decay*log N)+decay) * (rothNumberNat N:ℝ) := by
  let L := log (N:ℝ)
  have N1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have Lpos : 0 < L := log_pos N1
  let x := sqrt (L/decay)
  have xp : 0 < x := Real.sqrt_pos.2 (div_pos Lpos decay_pos)
  let d := ⌈x⌉₊
  have lower : x ≤ (d:ℝ) := Nat.le_ceil _
  have upper : (d:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one xp.le).le
  have dp : 0 < (d:ℝ) := xp.trans_le lower
  have dn : 0 < d := by exact_mod_cast dp
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast dn
  let u := L/(2*d)
  have un : 0 ≤ u := div_nonneg Lpos.le (by positivity)
  have twice : (d:ℝ)*(2*u)=L := by dsimp [u]; field_simp
  have exp2 : exp (2*u)=(exp u)^2 := by rw [two_mul, exp_add, pow_two]
  let m := ⌈exp u⌉₊
  have ml : exp u ≤ (m:ℝ) := Nat.le_ceil _
  have mp : 0 < m := by exact_mod_cast (lt_of_lt_of_le (exp_pos u) ml)
  have one : 1 ≤ exp u := Real.one_le_exp un
  have mu : (m:ℝ) ≤ 2*exp u := by linarith [(Nat.ceil_lt_add_one (exp_pos u).le : (m:ℝ)<exp u+1)]
  have fits : (N:ℝ) ≤ ((m:ℝ)^2)^d := calc
    _ = exp ((d:ℝ)*(2*u)) := by rw [twice,show L=log N from rfl,exp_log (by linarith)]
    _ = ((exp u)^2)^d := by rw [exp_nat_mul, exp2]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (exp_pos u).le ml 2) _
  have fitsN : N ≤ (m^2)^d := by exact_mod_cast fits
  have integer := roth_lower d m N mp (by omega) fitsN
  have raw : (N:ℝ)*117^d ≤ (700000*(d:ℝ)*m^2+1)*400^d*(rothNumberNat N:ℝ) := by
    exact_mod_cast integer
  have ratio : (N:ℝ) ≤ (700000*(d:ℝ)*m^2+1)*(400/117)^d*(rothNumberNat N:ℝ) := calc
    _ ≤ ((700000*(d:ℝ)*m^2+1)*400^d*(rothNumberNat N:ℝ))/117^d :=
      (le_div_iff₀ (by positivity)).mpr raw
    _ = _ := by rw [div_pow]; ring
  have e1 : 1 ≤ exp (2*u) := Real.one_le_exp (by linarith)
  have m2 : (m:ℝ)^2 ≤ 4*exp (2*u) := by
    rw [exp2]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m) mu 2]
  have pref : 700000*(d:ℝ)*m^2+1 ≤ 2800001*d*exp (2*u) := by
    nlinarith [mul_le_mul_of_nonneg_left m2 dp.le,one_le_mul_of_one_le_of_one_le d1 e1]
  have ex : (400/117:ℝ)^d=exp ((d:ℝ)*decay) := by rw [exp_nat_mul,decay,exp_log (by norm_num)]
  have x2 : x^2=L/decay := sq_sqrt (div_nonneg Lpos.le decay_pos.le)
  have ax2 : decay*x^2=L := by rw [x2]; field_simp [decay_pos.ne']
  have ax : decay*x=sqrt (decay*L) := by
    apply (sq_eq_sq₀ (mul_nonneg decay_pos.le xp.le) (sqrt_nonneg _)).mp
    rw [sq_sqrt (mul_nonneg decay_pos.le Lpos.le),← ax2]
    ring
  have du : 2*u ≤ decay*x := by
    apply (mul_le_mul_iff_right₀ dp).mp
    rw [twice]
    nlinarith [mul_le_mul_of_nonneg_left lower (mul_nonneg decay_pos.le xp.le)]
  have exponent : 2*u+(d:ℝ)*decay ≤ 2*sqrt (decay*L)+decay := by
    rw [← ax]
    nlinarith [mul_le_mul_of_nonneg_left upper decay_pos.le]
  calc
    _ ≤ (700000*(d:ℝ)*m^2+1)*(400/117)^d*(rothNumberNat N:ℝ) := ratio
    _ ≤ (2800001*d*exp (2*u))*exp ((d:ℝ)*decay)*(rothNumberNat N:ℝ) := by
      rw [ex]
      gcongr
    _ = 2800001*d*exp (2*u+d*decay)*(rothNumberNat N:ℝ) := by rw [exp_add]; ring
    _ ≤ 2800001*(1+x)*exp (2*sqrt (decay*L)+decay)*(rothNumberNat N:ℝ) := by
      gcongr
      linarith

end Erdos142Integer
