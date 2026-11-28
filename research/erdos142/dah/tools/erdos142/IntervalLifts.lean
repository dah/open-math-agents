import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142Interval

structure Band where
  time : ℤ
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Fits (v : List Band) (x h : ℝ) : Prop :=
  ∀ b ∈ v, b.lo < x + b.time * h ∧ x + b.time * h < b.hi

private def pairs (v : List Band) : List (Band × Band) :=
  v.flatMap fun a => (v.filter fun b => a.time < b.time).map fun b => (a,b)

private theorem pair_mem {p : Band × Band} {v : List Band} (hp : p ∈ pairs v) :
    p.1 ∈ v ∧ p.2 ∈ v ∧ p.1.time < p.2.time := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp rest
  obtain ⟨hbv,hlt⟩ := List.mem_filter.mp hb
  subst p
  exact ⟨ha,hbv,of_decide_eq_true hlt⟩

private def compatible (v : List Band) : Bool :=
  let ps := pairs v
  ps.all fun p => ps.all fun q =>
    (p.2.lo - p.1.hi) * (q.2.time - q.1.time) <
      (q.2.hi - q.1.lo) * (p.2.time - p.1.time)

private theorem compatible_of_fits {v : List Band} {x h : ℝ} (hv : Fits v x h) :
    compatible v = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨pa,pb,pt⟩ := pair_mem hp
  obtain ⟨qa,qb,qt⟩ := pair_mem hq
  have hp' : (0:ℝ) < p.2.time - p.1.time := by exact_mod_cast (sub_pos.mpr pt)
  have hq' : (0:ℝ) < q.2.time - q.1.time := by exact_mod_cast (sub_pos.mpr qt)
  have lower : (p.2.lo:ℝ)-p.1.hi < (p.2.time-p.1.time)*h := by
    linarith only [(hv _ pb).1, (hv _ pa).2]
  have upper : (q.2.time-q.1.time)*h < (q.2.hi:ℝ)-q.1.lo := by
    linarith only [(hv _ qb).2, (hv _ qa).1]
  apply decide_eq_true
  have result : ((p.2.lo:ℝ)-p.1.hi)*(q.2.time-q.1.time) <
      ((q.2.hi:ℝ)-q.1.lo)*(p.2.time-p.1.time) := by
    nlinarith only [mul_lt_mul_of_pos_right lower hq', mul_lt_mul_of_pos_right upper hp']
  exact_mod_cast result

/-- All chart words when the first point is in one period and the step lies in
the closed interval from zero to half the period. The argument counts steps. -/
def words : ℕ → List (List ℕ)
  | 0 => [[0],[1]]
  | n+1 => (words n).flatMap fun w => [w ++ [w.getLastD 0], w ++ [w.getLastD 0+1]]

def band (m a b : ℤ) (c j : ℕ) : Band :=
  let left := if c % 2 = 0 then a else b
  let right := if c % 2 = 0 then b else a
  ⟨j, c*m+left, (c+1)*m-right⟩

def bands (m a b : ℤ) (w : List ℕ) : List Band :=
  w.zipIdx.map fun (c,j) => band m a b c j

def ordinary (w : List ℕ) : Bool :=
  let start := w.headD 0
  w == List.replicate w.length start || w == (List.range w.length).map (start + ·)

private def certificate (m a b : ℤ) (n : ℕ) : Bool :=
  (words n).all fun w => ordinary w || !(compatible (bands m a b w))

private theorem certified {m a b : ℤ} {n : ℕ} {w : List ℕ} {x h : ℝ}
    (cert : certificate m a b n = true) (hw : w ∈ words n)
    (fit : Fits (bands m a b w) x h) : ordinary w = true := by
  have word := List.all_eq_true.mp cert w hw
  simpa [compatible_of_fits fit] using word

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem five {w : List ℕ} {x h : ℝ} (hw : w ∈ words 4)
    (hf : Fits (bands 7 2 1 w) x h) : ordinary w = true :=
  certified (by decide +kernel) hw hf

theorem seven {w : List ℕ} {x h : ℝ} (hw : w ∈ words 6)
    (hf : Fits (bands 28 7 3 w) x h) : ordinary w = true :=
  certified (by decide +kernel) hw hf

theorem nine {w : List ℕ} {x h : ℝ} (hw : w ∈ words 8)
    (hf : Fits (bands 12 3 1 w) x h) : ordinary w = true :=
  certified (by decide +kernel) hw hf

/-- Membership on the real line, in the periodic continuation of the two arcs. -/
def Inside (m a b : ℤ) (c : ℕ) (t : ℝ) : Prop :=
  (band m a b c 0).lo < t ∧ t < (band m a b c 0).hi

private theorem coarse {m a b : ℤ} {c : ℕ} {t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hin : Inside m a b c t) :
    (c:ℝ)*m < t ∧ t < ((c:ℝ)+1)*m := by
  have ar : (0:ℝ) ≤ a := by exact_mod_cast ha
  have br : (0:ℝ) ≤ b := by exact_mod_cast hb
  by_cases even : c % 2 = 0 <;> simp [Inside,band,even] at hin <;> constructor <;> linarith

private def trace (c : ℕ → ℕ) (n : ℕ) := (List.range (n+1)).map c

private theorem trace_add (c : ℕ → ℕ) (n : ℕ) :
    trace c (n+1) = trace c n ++ [c (n+1)] := by
  simp only [trace,List.range_succ (n:=n+1),List.map_append,List.map_cons,List.map_nil]

private theorem trace_last (c : ℕ → ℕ) (n : ℕ) : (trace c n).getLastD 0 = c n := by
  cases n with
  | zero => rfl
  | succ n => rw [trace_add,List.getLastD_concat]

private theorem trace_words {c : ℕ → ℕ} {n : ℕ} (first : c 0 = 0 ∨ c 0 = 1)
    (moves : ∀ j < n, c (j+1) = c j ∨ c (j+1) = c j + 1) :
    trace c n ∈ words n := by
  induction n with
  | zero => rcases first with e|e <;> simp [trace,words,e]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨trace c n,ih (fun j hj => moves j (by omega)),?_⟩
    rw [trace_add,trace_last]
    rcases moves n (by omega) with eq|eq <;> simp [eq]

private theorem trace_fits {m a b : ℤ} {c : ℕ → ℕ} {n : ℕ} {x h : ℝ}
    (keep : ∀ j ≤ n, Inside m a b (c j) (x+j*h)) : Fits (bands m a b (trace c n)) x h := by
  intro v hv
  obtain ⟨⟨c',j⟩,mem,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,within,index⟩ := List.mem_zipIdx mem
  simp [trace] at within index
  subst c'
  simpa [Inside,band] using keep j (by omega)

private theorem real_words {m a b : ℤ} {c : ℕ → ℕ} {n : ℕ} {x h : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x < 2*m)
    (hl : 0 ≤ h) (hu : h ≤ m) (keep : ∀ j ≤ n, Inside m a b (c j) (x+j*h)) :
    trace c n ∈ words n := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have bounds (j : ℕ) (hj : j ≤ n) := coarse ha hb (keep j hj)
  apply trace_words
  · have z := (bounds 0 (by omega)).1
    norm_num at z
    have cap : (c 0:ℝ) < 2 := by
      apply (lt_of_mul_lt_mul_right · pos.le)
      linarith
    have cap' : c 0 < 2 := by exact_mod_cast cap
    omega
  · intro j hj
    have left := bounds j (by omega)
    have right := bounds (j+1) (by omega)
    push_cast at right
    have lower : (c j:ℝ) < (c (j+1):ℝ)+1 := by
      apply (lt_of_mul_lt_mul_right · pos.le)
      linarith
    have upper : (c (j+1):ℝ) < (c j:ℝ)+2 := by
      apply (lt_of_mul_lt_mul_right · pos.le)
      linarith
    have l' : c j < c (j+1)+1 := by exact_mod_cast lower
    have u' : c (j+1) < c j+2 := by exact_mod_cast upper
    omega

/-- On a genuine real progression all chart labels are constant or increase by
one on every step; subtracting the chart origins therefore preserves affinity. -/
theorem real_lift {m a b : ℤ} {n : ℕ} {x h : ℝ} {c : ℕ → ℕ}
    (shape : (m=7 ∧ a=2 ∧ b=1 ∧ n=4) ∨ (m=28 ∧ a=7 ∧ b=3 ∧ n=6) ∨
      (m=12 ∧ a=3 ∧ b=1 ∧ n=8))
    (hx : x < 2*m) (hl : 0 ≤ h) (hu : h ≤ m)
    (keep : ∀ j ≤ n, Inside m a b (c j) (x+j*h)) :
    (∀ j ≤ n, c j = c 0) ∨ (∀ j ≤ n, c j = c 0+j) := by
  have ord : ordinary (trace c n) = true := by
    rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    all_goals
      have word := real_words (by decide) (by decide) (by decide) hx hl hu keep
      have fit := trace_fits keep
      first | exact five word fit | exact seven word fit | exact nine word fit
  have start : (trace c n).headD 0 = c 0 := by
    simp [trace,List.range_succ_eq_map]
  rcases Bool.or_eq_true _ _ |>.mp ord with flat | rising
  · left
    intro j hj
    simp only [start] at flat
    have same := List.getElem_of_eq (beq_iff_eq.mp flat) (i:=j)
      (show j < (trace c n).length by simpa [trace] using Nat.lt_succ_of_le hj)
    simpa [trace] using same
  · right
    intro j hj
    simp only [start] at rising
    have same := List.getElem_of_eq (beq_iff_eq.mp rising) (i:=j)
      (show j < (trace c n).length by simpa [trace] using Nat.lt_succ_of_le hj)
    simpa [trace] using same

end Erdos142Interval
