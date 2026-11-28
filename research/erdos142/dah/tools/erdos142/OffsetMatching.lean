import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Max

namespace Erdos142Offset

open Finset

/-- An off-center midpoint equation, in either direction. The midpoint row
can coincide with one endpoint row. -/
def Offset (h x y z : ℕ) : Prop :=
  x+z=2*y+h ∨ x+z+h=2*y

noncomputable def edges (A : Finset ℕ) (h : ℕ) : Finset (Finset ℕ) := by
  classical
  exact A.powerset.filter (fun e =>
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, Offset h x y z ∧ e={x,y,z})

def Matching (M : Finset (Finset ℕ)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

private theorem maximal_matching (E : Finset (Finset ℕ)) :
    ∃ M ⊆ E, Matching M ∧
      ∀ e ∈ E, e ∈ M ∨ ∃ f ∈ M, ¬ Disjoint e f := by
  classical
  let candidates := E.powerset.filter Matching
  have ne : candidates.Nonempty := ⟨∅, mem_filter.mpr ⟨by simp, by simp [Matching]⟩⟩
  obtain ⟨M,hm,largest⟩ := candidates.exists_max_image card ne
  obtain ⟨he,hmatch⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp he,hmatch,?_⟩
  intro e he
  by_cases used : e ∈ M
  · exact Or.inl used
  right
  by_contra! compatible
  have good : Matching (insert e M) := by
    intro a ha b hb ab
    by_cases ae : a=e
    · subst a
      exact compatible b ((mem_insert.mp hb).resolve_left (Ne.symm ab))
    have am := (mem_insert.mp ha).resolve_left ae
    by_cases beq : b=e
    · subst b
      exact (compatible a am).symm
    exact hmatch _ am _ ((mem_insert.mp hb).resolve_left beq) ab
  have ins : insert e M ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he (mem_powerset.mp (mem_filter.mp hm).1)),good⟩
  have h := largest (insert e M) ins
  simp [card_insert_of_notMem used] at h

private theorem doubled_rows {n h : ℕ} (odd : h%2=1) (B : Finset ℕ)
    (bounded : B ⊆ range n) (free : ThreeAPFree (B : Set ℕ))
    (clean : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ¬ Offset h x y z) :
    2*B.card ≤ rothNumberNat (2*n+(h-1)) := by
  let even := B.image (fun x => 2*x)
  let shifted := B.image (fun x => 2*x+h)
  apply ThreeAPFree.le_rothNumberNat (even ∪ shifted)
  · intro x hx y hy z hz eq
    rcases mem_union.mp hx with hx | hx <;>
      rcases mem_union.mp hy with hy | hy <;>
      rcases mem_union.mp hz with hz | hz
    all_goals
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      first
      | omega
      | exact (clean u hu v hv w hw (Or.inl (by omega))).elim
      | exact (clean u hu v hv w hw (Or.inr (by omega))).elim
      | have uv : u=v := free hu hv hw (show u+w=v+v by omega)
        omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx <;>
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx <;>
      have hb := mem_range.mp (bounded hu) <;> omega
  · have dis : Disjoint even shifted := by
      apply disjoint_left.mpr
      intro x hx hs
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,eq⟩ := mem_image.mp hs
      omega
    have ec : even.card=B.card := card_image_of_injective _ (by intro x y eq; dsimp at eq; omega)
    have sc : shifted.card=B.card := card_image_of_injective _ (by intro x y eq; dsimp at eq; omega)
    rw [card_union_of_disjoint dis,ec,sc]
    omega

/-- A deficit at doubling forces many vertex-disjoint off-center midpoint
equations in the original set, for each choice of the odd shift. -/
theorem deficit_forces_matching {n h : ℕ} (odd : h%2=1) (A : Finset ℕ)
    (bounded : A ⊆ range n) (free : ThreeAPFree (A : Set ℕ)) :
    ∃ M ⊆ edges A h, Matching M ∧
      2*A.card ≤ rothNumberNat (2*n)+rothNumberNat (h-1)+6*M.card := by
  classical
  obtain ⟨M,hm,matching,maximal⟩ := maximal_matching (edges A h)
  refine ⟨M,hm,matching,?_⟩
  let U := M.biUnion id
  let B := A \ U
  have cap (e : Finset ℕ) (he : e ∈ M) : e.card ≤ 3 := by
    obtain ⟨x,_,y,_,z,_,_,rfl⟩ := (mem_filter.mp (hm he)).2
    have h1 := card_insert_le x {y,z}
    have h2 := card_insert_le y {z}
    simp only [card_singleton] at h2
    omega
  have mass : U.card ≤ M.card*3 := by
    calc
      _ ≤ ∑ e ∈ M, e.card := card_biUnion_le
      _ ≤ ∑ _e ∈ M, 3 := sum_le_sum cap
      _ = _ := by simp
  have ua : U ⊆ A := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    exact (mem_powerset.mp (mem_filter.mp (hm he)).1) xe
  have count : B.card+U.card=A.card := card_sdiff_add_card_eq_card ua
  have ba : B ⊆ A := sdiff_subset
  have clean : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ¬ Offset h x y z := by
    intro x hx y hy z hz bad
    let e : Finset ℕ := {x,y,z}
    have eb : e ⊆ B := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have edge : e ∈ edges A h := mem_filter.mpr ⟨mem_powerset.mpr (eb.trans ba),
      x,ba hx,y,ba hy,z,ba hz,bad,rfl⟩
    have avoids {f : Finset ℕ} (hf : f ∈ M) : Disjoint e f := by
      apply disjoint_left.mpr
      intro w hw fw
      exact (mem_sdiff.mp (eb hw)).2 (mem_biUnion.mpr ⟨f,hf,fw⟩)
    rcases maximal e edge with he | ⟨f,hf,hit⟩
    · exact disjoint_left.mp (avoids he) (show x ∈ e by simp [e]) (by simp [e])
    · exact hit (avoids hf)
  have packed := doubled_rows odd B (ba.trans bounded) (free.mono ba) clean
  have divide := rothNumberNat_add_le (2*n) (h-1)
  omega

private theorem matching_cover {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (support : ι → Finset ℕ) (r : ℕ)
    (nonempty : ∀ t ∈ T, (support t).Nonempty)
    (arity : ∀ t ∈ T, (support t).card ≤ r) :
    ∃ M ⊆ T.image support, Matching M ∧
      (M.biUnion id).card ≤ M.card*r ∧
      T.card ≤ ∑ x ∈ M.biUnion id, (T.filter fun t => x ∈ support t).card := by
  classical
  obtain ⟨M,sub,hmatch,maximal⟩ := maximal_matching (T.image support)
  refine ⟨M,sub,hmatch,?_⟩
  let U := M.biUnion id
  let incident := fun x => T.filter (fun t => x ∈ support t)
  have cap (e : Finset ℕ) (he : e ∈ M) : e.card ≤ r := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (sub he)
    exact arity t ht
  have rows : U.card ≤ M.card*r := by
    calc
      _ ≤ ∑ e ∈ M, e.card := card_biUnion_le
      _ ≤ ∑ _e ∈ M, r := sum_le_sum cap
      _ = _ := by simp
  have cover : T ⊆ U.biUnion incident := by
    intro t ht
    have edge := mem_image_of_mem support ht
    rcases maximal (support t) edge with used | ⟨e,he,overlap⟩
    · obtain ⟨x,hx⟩ := nonempty t ht
      exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨support t,used,hx⟩,
        mem_filter.mpr ⟨ht,hx⟩⟩
    · obtain ⟨x,xt,xe⟩ := not_disjoint_iff.mp overlap
      exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨e,he,xe⟩,
        mem_filter.mpr ⟨ht,xt⟩⟩
  refine ⟨rows,?_⟩
  calc
    _ ≤ (U.biUnion incident).card := card_le_card cover
    _ ≤ ∑ x ∈ U, (incident x).card := card_biUnion_le

/-- Extract disjoint supports from indexed tuples of bounded degree. Different
tuples may have the same support and a tuple can have repeated coordinates. -/
theorem bounded_degree_matching {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (support : ι → Finset ℕ) (r d : ℕ)
    (nonempty : ∀ t ∈ T, (support t).Nonempty)
    (arity : ∀ t ∈ T, (support t).card ≤ r)
    (degree : ∀ x, (T.filter fun t => x ∈ support t).card ≤ d) :
    ∃ M ⊆ T.image support, Matching M ∧ T.card ≤ r*d*M.card := by
  obtain ⟨M,sub,hmatch,rows,cover⟩ := matching_cover T support r nonempty arity
  refine ⟨M,sub,hmatch,?_⟩
  let U := M.biUnion id
  calc
    T.card ≤ ∑ x ∈ U, (T.filter fun t => x ∈ support t).card := cover
    _ ≤ ∑ _x ∈ U, d := sum_le_sum (fun x _ => degree x)
    _ = U.card*d := by simp
    _ ≤ M.card*r*d := Nat.mul_le_mul_right _ rows
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]

/-- A maximal matching pays for all indexed tuples using the second moment of
the vertex degrees. Shift labels can be included in the vertex encoding. -/
theorem second_moment_matching {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (support : ι → Finset ℕ) (r : ℕ)
    (nonempty : ∀ t ∈ T, (support t).Nonempty)
    (arity : ∀ t ∈ T, (support t).card ≤ r) :
    ∃ M ⊆ T.image support, Matching M ∧
      T.card^2 ≤ M.card*r*∑ x ∈ T.biUnion support, (T.filter fun t => x ∈ support t).card^2 := by
  classical
  obtain ⟨M,sub,hmatch,rows,cover⟩ := matching_cover T support r nonempty arity
  refine ⟨M,sub,hmatch,?_⟩
  let U := M.biUnion id
  let d := fun x => (T.filter fun t => x ∈ support t).card
  have included : U ⊆ T.biUnion support := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (sub he)
    exact mem_biUnion.mpr ⟨t,ht,xe⟩
  calc
    T.card^2 ≤ (∑ x ∈ U, d x)^2 := Nat.pow_le_pow_left cover _
    _ ≤ U.card*∑ x ∈ U, (d x)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ M.card*r*∑ x ∈ T.biUnion support, (d x)^2 :=
      Nat.mul_le_mul rows (sum_le_sum_of_subset_of_nonneg included (by intros; omega))

end Erdos142Offset
