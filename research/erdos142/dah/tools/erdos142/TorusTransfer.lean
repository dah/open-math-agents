import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace Erdos142Transfer

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A finite group version of the random torus-line argument. The set D
contains all differences of endpoints of midpoint triples in the chosen shell.
The conclusion is a lower estimate for the actual ordinary Roth number. -/
theorem finite_projection (N : ℕ) (B D : Finset G)
    (close : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → z-x ∈ D)
    (injective : ∀ j ∈ Icc 1 (N-1), Function.Injective (fun v : G => j • v))
    (room : (N-1)*D.card < Fintype.card G) :
    N*B.card ≤ Fintype.card G * rothNumberNat N := by
  classical
  let bad := fun j : ℕ => univ.filter (fun v : G => j • v ∈ D)
  let badAll := (Icc 1 (N-1)).biUnion bad
  have cap (j : ℕ) (hj : j ∈ Icc 1 (N-1)) : (bad j).card ≤ D.card := by
    have inc : (bad j).image (fun v => j • v) ⊆ D := by
      rintro _ hh
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
      exact (mem_filter.mp hv).2
    simpa only [card_image_of_injective _ (injective j hj)] using card_le_card inc
  have small : badAll.card < Fintype.card G := calc
    _ ≤ ∑ j ∈ Icc 1 (N-1), (bad j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ Icc 1 (N-1), D.card := sum_le_sum cap
    _ = (N-1)*D.card := by simp
    _ < _ := room
  obtain ⟨v,hv⟩ : ∃ v : G, v ∉ badAll := by
    by_contra! all
    have eq : badAll=univ := eq_univ_of_forall all
    simp [eq] at small
  have avoids (j : ℕ) (hj : j ∈ Icc 1 (N-1)) : j • v ∉ D := by
    intro h
    exact hv (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  let T := fun w : G => (range N).filter (fun i => w+i • v ∈ B)
  have capacities (w : G) : (T w).card ≤ rothNumberNat N := by
    apply ThreeAPFree.le_rothNumberNat (T w) _ (fun _ h => mem_range.mp (mem_filter.mp h).1) rfl
    intro x hx y hy z hz eq
    have cross {a b c : ℕ} (ha : a ∈ T w) (hb : b ∈ T w) (hc : c ∈ T w)
        (mid : a+c=b+b) (lt : a < c) : False := by
      have mc : w+a • v+(w+c • v)=w+b • v+(w+b • v) := calc
        _ = (w+w)+(a+c) • v := by rw [add_nsmul]; abel
        _ = _ := by rw [mid,add_nsmul]; abel
      have near := close _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2 mc
      have cd : c=(c-a)+a := (Nat.sub_add_cancel lt.le).symm
      have diff : w+c • v-(w+a • v)=(c-a) • v := calc
        _ = w+((c-a) • v+a • v)-(w+a • v) := by conv_lhs => rw [cd,add_nsmul]
        _ = _ := by abel
      rw [diff] at near
      have endpt := mem_range.mp (mem_filter.mp hc).1
      exact avoids _ (mem_Icc.mpr ⟨by omega,by omega⟩) near
    by_contra ne
    rcases lt_or_ge x z with lt | ge
    · exact cross hx hy hz eq lt
    · exact cross hz hy hx (by omega) (by omega)
  have translate (t : G) : (univ.filter fun w : G => w+t ∈ B).card=B.card := by
    let S := univ.filter (fun w : G => w+t ∈ B)
    have eq : S.image (·+t)=B := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hw).2
      · intro hx
        exact mem_image.mpr ⟨x-t,mem_filter.mpr ⟨mem_univ _,by simpa using hx⟩,by simp⟩
    have inj : Function.Injective (fun w : G => w+t) := fun _ _ h => add_right_cancel h
    change S.card=B.card
    rw [← eq,card_image_of_injective _ inj]
  calc
    N*B.card = ∑ i ∈ range N, ∑ w : G, (if w+i • v ∈ B then 1 else 0 : ℕ) := by
      simp [translate]
    _ = ∑ w : G, ∑ i ∈ range N, (if w+i • v ∈ B then 1 else 0 : ℕ) := sum_comm
    _ = ∑ w : G, (T w).card := by simp [T]
    _ ≤ ∑ _w : G, rothNumberNat N := sum_le_sum (fun w _ => capacities w)
    _ = _ := by simp

/-- In prime characteristic all positive index differences below p are units. -/
theorem prime_projection {p : ℕ} [Fact p.Prime] (d N : ℕ) (less : N ≤ p)
    (B D : Finset (Fin d → ZMod p))
    (close : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → z-x ∈ D)
    (room : (N-1)*D.card < p^d) : N*B.card ≤ p^d*rothNumberNat N := by
  have group_card : Fintype.card (Fin d → ZMod p)=p^d := by simp
  rw [← group_card] at room ⊢
  apply finite_projection N B D close _ room
  intro j hj a b eq
  have bounds := mem_Icc.mp hj
  have nz : (j : ZMod p) ≠ 0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff j p).mp h
    have pj := Nat.le_of_dvd (show 0 < j by omega) dvd
    omega
  funext i
  have same := congrFun eq i
  simp only [Pi.smul_apply,nsmul_eq_mul] at same
  exact mul_left_cancel₀ nz same

omit [Fintype G] [DecidableEq G] in
/-- A Cartesian power of a single midpoint inequality controls every endpoint
difference in a shell of the summed height. -/
theorem product_shell_close (d : ℕ) (T : Set G) (H W : G → ℝ)
    (block : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → W (z-x) ≤ H x+H z-2*H y)
    (B D : Finset (Fin d → G)) (level width : ℝ)
    (inside : ∀ x ∈ B, ∀ i, x i ∈ T)
    (shell : ∀ x ∈ B, level ≤ ∑ i, H (x i) ∧ (∑ i, H (x i)) < level+width)
    (ball : ∀ u : Fin d → G, (∑ i, W (u i)) < 2*width → u ∈ D) :
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → z-x ∈ D := by
  intro x hx y hy z hz mid
  apply ball
  have coordinate (i : Fin d) : W (z i-x i) ≤ H (x i)+H (z i)-2*H (y i) :=
    block _ (inside x hx i) _ (inside y hy i) _ (inside z hz i) (congrFun mid i)
  have total := sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => coordinate i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at total
  change (∑ i, W (z i-x i)) < 2*width
  linarith [(shell x hx).2, (shell z hz).2, (shell y hy).1]

/-- A bound for the ordinary interval Roth number directly from a shell
and a single-coordinate block, in any finite abelian group. -/
theorem product_shell_projection (d N : ℕ) (T : Set G) (H W : G → ℝ)
    (block : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x+z=y+y → W (z-x) ≤ H x+H z-2*H y)
    (B D : Finset (Fin d → G)) (level width : ℝ)
    (inside : ∀ x ∈ B, ∀ i, x i ∈ T)
    (shell : ∀ x ∈ B, level ≤ ∑ i, H (x i) ∧ (∑ i, H (x i)) < level+width)
    (ball : ∀ u : Fin d → G, (∑ i, W (u i)) < 2*width → u ∈ D)
    (injective : ∀ j ∈ Icc 1 (N-1), Function.Injective (fun v : G => j • v))
    (room : (N-1)*D.card < Fintype.card G ^ d) :
    N*B.card ≤ Fintype.card G ^ d * rothNumberNat N := by
  have group_card : Fintype.card (Fin d → G) = Fintype.card G ^ d := by simp
  rw [← group_card] at room ⊢
  apply finite_projection N B D (product_shell_close d T H W block B D level width inside shell ball) _ room
  intro j hj a b h
  exact funext (fun i => injective j hj (congrFun h i))

end Erdos142Transfer
