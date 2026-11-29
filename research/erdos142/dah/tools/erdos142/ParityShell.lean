import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142ParityShell

/-- The quadratic carry contrast has absolute value below one in this arc. -/
theorem quadratic_contrast_small (a b d e : ℝ)
    (ha : 0 < a ∧ a < 1/3) (hb : 0 < b ∧ b < 1/3)
    (hd : 0 < d ∧ d < 1/3) (he : 0 < e ∧ e < 1/3) :
    -1 < -a+2*b-2*d+e ∧ -a+2*b-2*d+e < 1 := by
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  obtain ⟨_, _⟩ := hd
  obtain ⟨_, _⟩ := he
  constructor <;> linarith

/-- The square contrast on eight values isolates the ordinary quadratic part. -/
theorem eight_squares (a b c d e f g h : ℝ)
    (he : e = a-2*b+2*d) (hf : f = b-2*c+2*e)
    (hg : g = c-2*d+2*f) (hh : h = d-2*e+2*g) :
    a^2-b^2-3*c^2+3*d^2+3*e^2-3*f^2-g^2+h^2 =
      12*(a-b-c+d)^2 := by
  rw [hh, hg, hf, he]
  ring

/-- The square contrast on fourteen values isolates the ordinary quartic part. -/
theorem fourteen_squares (a b c d e f g h i j k l m n : ℝ)
    (hg : g = a-4*b+5*c-5*e+4*f)
    (hh : h = b-4*c+5*d-5*f+4*g)
    (hi : i = c-4*d+5*e-5*g+4*h)
    (hj : j = d-4*e+5*f-5*h+4*i)
    (hk : k = e-4*f+5*g-5*i+4*j)
    (hl : l = f-4*g+5*h-5*j+4*k)
    (hm : m = g-4*h+5*i-5*k+4*l)
    (hn : n = h-4*i+5*j-5*l+4*m) :
    a^2-3*b^2-2*c^2+14*d^2-5*e^2-25*f^2+20*g^2+20*h^2-
      25*i^2-5*j^2+14*k^2-2*l^2-3*m^2+n^2 =
        560*(a-3*b+2*c+2*d-3*e+f)^2 := by
  rw [hn, hm, hl, hk, hj, hi, hh, hg]
  ring

end Erdos142ParityShell

#print axioms Erdos142ParityShell.quadratic_contrast_small
#print axioms Erdos142ParityShell.eight_squares
#print axioms Erdos142ParityShell.fourteen_squares
