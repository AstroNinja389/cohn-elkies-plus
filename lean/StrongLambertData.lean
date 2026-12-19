import StrongLogBounds

noncomputable section
open Real Set
namespace Quantitative.Lambert

def top (v w u : ℝ) := 1-8*(v-6*w+8*u)
def bot (P v w u : ℝ) := 1-8*P*(v-5*w+4*u)

structure Data (x v w u : ℝ) : Prop where
  pos : 0 ≤ x
  small : x ≤ 0.0184
  vmin : x+3*x^2 ≤ v
  vmax : v ≤ x+3*x^2+5*x^3
  wmin : x^2 ≤ w
  wmax : w ≤ x^2+4*x^4
  umin : 0 ≤ u
  umax : u ≤ 2*x^4

variable {x v w u : ℝ} (h : Data x v w u)
include h

theorem Data.powers :
    x^3 ≤ 0.0184*x^2 ∧ x^4 ≤ 0.00034*x^2 ∧ x^4 ≤ 0.0184*x^3 := by
  have hh := mul_le_mul_of_nonneg_right h.small (sq_nonneg x)
  have he := mul_le_mul_of_nonneg_right h.small (pow_nonneg h.pos 3)
  refine ⟨?_,?_,?_⟩ <;> linarith only [hh,he,sq_nonneg x]

theorem Data.top_bounds :
    1-8*x+23*x^2 ≤ top v w u ∧ top v w u ≤ 1-7.55*x := by
  obtain ⟨h₁,h₂,h₃⟩ := h.powers
  unfold top
  constructor
  · linarith only [h.vmax,h.wmin,h.umax,h₁,h₂,sq_nonneg x]
  linarith only [h.vmin,h.wmax,h.umin,h₂,mul_le_mul_of_nonneg_right h.small h.pos,h.pos]

theorem Data.bot_bounds {P : ℝ} (hp : 0 ≤ P) :
    1-8*P*x ≤ bot P v w u ∧ bot P v w u ≤ 1-8*P*(x-2.1*x^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.powers
  unfold bot
  constructor
  · apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (by linarith only [h.vmax,h.wmin,h.umax,h₁,h₂,sq_nonneg x])
      (by positivity)
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (by linarith only [h.vmin,h.wmax,h.umin,h₂,sq_nonneg x])
    (by positivity)

theorem Data.diff : v-w ≤ x+2.1*x^2 := by
  linarith only [h.vmax,h.wmin,h.powers.1,sq_nonneg x]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.Data.top_bounds
#print axioms Quantitative.Lambert.Data.bot_bounds
