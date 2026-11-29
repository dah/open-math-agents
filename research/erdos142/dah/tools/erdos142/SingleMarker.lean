import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142SingleMarker

/-- Two old coordinates with a new midpoint have an ordinary sum. -/
theorem old_sum {x z u : ℝ} {j : ℤ} (hx : 0 < x) (hx' : x < 1/2)
    (hz : 0 < z) (hz' : z < 1/2) (hu : 0 < u) (hu' : u < 1/2)
    (h : x+z=u+(j:ℝ)) : x+z=u := by
  have a : (-1 : ℝ) < (j:ℝ) := by linarith
  have b : (j:ℝ) < (1:ℝ) := by linarith
  have ai : (-1 : ℤ) < j := by exact_mod_cast a
  have bi : j < (1 : ℤ) := by exact_mod_cast b
  have eq : j=0 := by omega
  simpa [eq] using h

/-- A mixed triple with a new midpoint more than doubles its marker at the new endpoint. -/
theorem mixed {x u v : ℝ} {j : ℤ} (hx : 0 < x) (hx' : x < 1/2)
    (hu : 0 < u) (hu' : u < 1/2) (hv : 0 < v) (hv' : v < 1/2)
    (h : x+(1+v)/2=u+(j:ℝ)) : 2*u < v := by
  have a : (0:ℝ) < (j:ℝ) := by linarith
  have b : (j:ℝ) < (2:ℝ) := by linarith
  have ai : (0 : ℤ) < j := by exact_mod_cast a
  have bi : j < (2 : ℤ) := by exact_mod_cast b
  have eq : j=1 := by omega
  rw [eq] at h
  norm_num at h
  linarith

theorem mixed_square {e u v : ℝ} (he : 0 < e) (hu : e < u) (hv : 2*u < v) :
    2*e^2 < v^2-2*u^2 := by
  have a := mul_pos (show 0<v-2*u by linarith) (show 0<v+2*u by linarith)
  have b := mul_pos (show 0<u-e by linarith) (show 0<u+e by linarith)
  nlinarith

theorem square_surplus {x y z : ℝ} (h : x+z=2*y) :
    x^2+z^2-2*y^2=(x-z)^2/2 := by
  nlinarith [congrArg (fun t : ℝ => t^2) h]

end Erdos142SingleMarker

#print axioms Erdos142SingleMarker.old_sum
#print axioms Erdos142SingleMarker.mixed
#print axioms Erdos142SingleMarker.mixed_square
#print axioms Erdos142SingleMarker.square_surplus
