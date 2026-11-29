import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos142SumDifference

/-- Digits in increasing order of place, followed by one integer label. -/
def pack (q : ℤ) : List ℤ → ℤ → ℤ
  | [], h => h
  | a :: x, h => a+q*pack q x h

def height : List ℤ → ℤ
  | [] => 0
  | a :: x => a^2+height x

private def small (q : ℤ) (x : List ℤ) := ∀ a ∈ x, 0 ≤ a ∧ 2*a < q

private theorem peel (q : ℤ) (hq : 0 < q) (x y z : List ℤ)
    (xy : x.length=y.length) (xz : x.length=z.length)
    (sx : small q x) (sy : small q y) (sz : small q z) (u v w : ℤ)
    (eq : pack q x u + pack q z w = 2*pack q y v) :
    u+w=2*v ∧ 2*height y ≤ height x+height z ∧
      (height x+height z=2*height y → x=y ∧ z=y) := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | cons => simp at xy
    | nil =>
      cases z with
      | cons => simp at xz
      | nil => simpa [pack,height] using eq
  | cons a x ih =>
    cases y with
    | nil => simp at xy
    | cons b y =>
      cases z with
      | nil => simp at xz
      | cons c z =>
        have ha := sx a (by simp)
        have hb := sy b (by simp)
        have hc := sz c (by simp)
        simp only [pack] at eq
        have dvd : q ∣ a+c-2*b := ⟨2*pack q y v-pack q x u-pack q z w, by
          linear_combination eq⟩
        have low : a+c=2*b := by
          have mag : (a+c-2*b).natAbs < q.natAbs := by omega
          have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd mag
          omega
        have tailZero : q*(pack q x u+pack q z w-2*pack q y v)=0 := by
          linear_combination eq-low
        have tail : pack q x u+pack q z w=2*pack q y v := by
          have := (mul_eq_zero.mp tailZero).resolve_left hq.ne'
          omega
        obtain ⟨label,nonnegative,strict⟩ := ih y z (by simpa using xy) (by simpa using xz)
          (fun i hi => sx i (by simp [hi])) (fun i hi => sy i (by simp [hi]))
          (fun i hi => sz i (by simp [hi])) tail
        have identity : 2*(a^2+c^2-2*b^2) - (a-c)^2 = 0 := by
          linear_combination (a+c+2*b)*low
        have convex : 2*b^2 ≤ a^2+c^2 := by nlinarith only [identity,sq_nonneg (a-c)]
        refine ⟨label, by simp only [height]; omega, ?_⟩
        intro equal
        simp only [height] at equal
        have same : (a-c)^2=0 := by omega
        have ac := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp same)
        have ab : a=b := by omega
        obtain ⟨left,right⟩ := strict (by omega)
        simp [left,right,ab,ac.symm]

/-- The integer graph of the quadratic height is three-term-free, including
all carries across the digits and the final height coordinate. -/
theorem quadratic_graph (q : ℤ) (hq : 0 < q) (x y z : List ℤ)
    (xy : x.length=y.length) (xz : x.length=z.length)
    (bounds : ∀ a ∈ x++y++z, 0 ≤ a ∧ 2*a < q)
    (eq : pack q x (height x)+pack q z (height z)=2*pack q y (height y)) :
    x=y ∧ z=y := by
  obtain ⟨label,_,strict⟩ := peel q hq x y z xy xz
    (fun a ha => bounds a (by simp [ha])) (fun a ha => bounds a (by simp [ha]))
    (fun a ha => bounds a (by simp [ha])) _ _ _ eq
  exact strict label

private def plusSeed : Finset ℤ := {0,1,3,4,8,9,10,11,14,17,18,19}
private def minusSeed : Finset ℤ := {0,1,2,4}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem seed_counts :
    (plusSeed.image₂ (·+·) plusSeed).card=39 ∧ (plusSeed.image₂ (·-·) plusSeed).card=37 ∧
    (minusSeed.image₂ (·+·) minusSeed).card=8 ∧ (minusSeed.image₂ (·-·) minusSeed).card=9 := by
  decide

end Erdos142SumDifference

#print axioms Erdos142SumDifference.quadratic_graph
#print axioms Erdos142SumDifference.seed_counts
