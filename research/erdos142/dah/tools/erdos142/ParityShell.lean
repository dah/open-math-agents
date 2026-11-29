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

/-- The sixteen-point contrast on a quartic with an alternating quadratic part. -/
theorem sixteen_squares (a b c d e f g h i j k l m n o p : ℝ)
    (hi : i = a - 2*b - 2*c + 6*d - 6*f + 2*g + 2*h)
    (hj : j = b - 2*c - 2*d + 6*e - 6*g + 2*h + 2*i)
    (hk : k = c - 2*d - 2*e + 6*f - 6*h + 2*i + 2*j)
    (hl : l = d - 2*e - 2*f + 6*g - 6*i + 2*j + 2*k)
    (hm : m = e - 2*f - 2*g + 6*h - 6*j + 2*k + 2*l)
    (hn : n = f - 2*g - 2*h + 6*i - 6*k + 2*l + 2*m)
    (ho : o = g - 2*h - 2*i + 6*j - 6*l + 2*m + 2*n)
    (hp : p = h - 2*i - 2*j + 6*k - 6*m + 2*n + 2*o) :
    a^2 - b^2 - 7*c^2 + 7*d^2 + 21*e^2 - 21*f^2 - 35*g^2 + 35*h^2 +
      35*i^2 - 35*j^2 - 21*k^2 + 21*l^2 + 7*m^2 - 7*n^2 - o^2 + p^2 =
      140*(a - b - 3*c + 3*d + 3*e - 3*f - g + h)^2 := by
  have hj' : j = 2*a - 3*b - 6*c + 10*d + 6*e - 12*f - 2*g + 6*h := by
    linarith only [hi, hj]
  have hk' : k = 6*a - 10*b - 15*c + 30*d + 10*e - 30*f + 10*h := by
    linarith only [hi, hj, hk]
  have hl' : l = 10*a - 14*b - 30*c + 45*d + 30*e - 50*f - 10*g + 20*h := by
    linarith only [hi, hj, hk, hl]
  have hm' : m = 20*a - 30*b - 54*c + 90*d + 45*e - 90*f - 10*g + 30*h := by
    linarith only [hi, hj, hk, hl, hm]
  have hn' : n = 30*a - 40*b - 90*c + 126*d + 90*e - 135*f - 30*g + 50*h := by
    linarith only [hi, hj, hk, hl, hm, hn]
  have ho' : o = 50*a - 70*b - 140*c + 210*d + 126*e - 210*f - 35*g + 70*h := by
    linarith only [hi, hj, hk, hl, hm, hn, ho]
  have hp' : p = 70*a - 90*b - 210*c + 280*d + 210*e - 294*f - 70*g + 105*h := by
    linarith only [hi, hj, hk, hl, hm, hn, ho, hp]
  rw [hi, hj', hk', hl', hm', hn', ho', hp']
  ring

end Erdos142ParityShell

#print axioms Erdos142ParityShell.quadratic_contrast_small
#print axioms Erdos142ParityShell.eight_squares
#print axioms Erdos142ParityShell.fourteen_squares
#print axioms Erdos142ParityShell.sixteen_squares
