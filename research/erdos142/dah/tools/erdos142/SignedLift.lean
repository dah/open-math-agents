import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Erdos142SignedLift

def point (q : ℕ) (b : ℤ → ℤ) (x : ℤ) : ZMod (2*q) := ((x + q*b x : ℤ) : ZMod (2*q))

/-- A carry t labels an endpoint constraint. Only the upper bits of the endpoints enter it. -/
def consistent (q : ℤ) (s : Set ℤ) (b : ℤ → ℤ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y →
    ∀ t : ℤ, x+z-2*y = q*t → (t+b x+b z) % 2 = 1

theorem carry_iff {q x y z i j k t : ℤ} (hq : q ≠ 0) (ht : x+z-2*y = q*t) :
    2*q ∣ (x+q*i)+(z+q*k)-2*(y+q*j) ↔ (t+i+k) % 2 = 0 := by
  have e : (x+q*i)+(z+q*k)-2*(y+q*j) = q*(t+i+k-2*j) := calc
    _ = (x+z-2*y)+q*(i+k-2*j) := by ring
    _ = _ := by rw [ht]; ring
  rw [e, mul_comm 2 q, mul_dvd_mul_iff_left hq]
  omega

theorem free_iff (q : ℕ) (hq : 0 < q) (s : Set ℤ)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (q : ℤ)) (b : ℤ → ℤ) :
    ThreeAPFree (point q b '' s) ↔ consistent q s b := by
  have hpos : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have inj : Set.InjOn (point q b) s := by
    intro x hx y hy he
    have hm := (ZMod.intCast_eq_intCast_iff _ _ (2*q)).1 he
    have hd : (q : ℤ) ∣ ((2*q : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
    have hxy : x ≡ y [ZMOD (q : ℤ)] := by
      simpa only [mul_comm (q : ℤ), Int.add_mul_modulus_modEq_iff,
        Int.modEq_add_mul_modulus_iff] using hm.of_dvd hd
    change x % q = y % q at hxy
    simpa only [Int.emod_eq_of_lt (hs x hx).1 (hs x hx).2,
      Int.emod_eq_of_lt (hs y hy).1 (hs y hy).2] using hxy
  have triple (x y z : ℤ) :
      point q b x + point q b z = point q b y + point q b y ↔
      2*(q : ℤ) ∣ (x+q*b x)+(z+q*b z)-2*(y+q*b y) := by
    unfold point
    rw [← Int.cast_add, ← Int.cast_add, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [two_mul, Nat.cast_add]
  constructor
  · intro hf x hx y hy z hz hne t ht
    have hn : (t+b x+b z) % 2 ≠ 0 := by
      intro h0
      have e := (triple x y z).2 ((carry_iff hpos ht).2 h0)
      exact hne (inj hx hy (hf ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩ e))
    omega
  · rintro hc _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ he
    by_contra hne
    have hxy : x ≠ y := fun e => hne (congrArg (point q b) e)
    obtain ⟨v,hv⟩ := (triple x y z).1 he
    let t := 2*v-(b x+b z-2*b y)
    have ht : x+z-2*y = (q : ℤ)*t := calc
      _ = (x+q*b x)+(z+q*b z)-2*(y+q*b y)-q*(b x+b z-2*b y) := by ring
      _ = _ := by rw [hv]; dsimp [t]; ring
    have ho := hc hx hy hz hxy t ht
    dsimp [t] at ho
    omega

end Erdos142SignedLift
