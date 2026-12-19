import StrongLambertG2
import StrongLambertDisc
import StrongLambertRadius

noncomputable section
open Real
namespace Quantitative.Lambert

def step (P : ℝ) := π^2/(2*P)
def A (t : ℝ) := 2*(v t-3*v (2*t)+2*v (4*t))
def B (t : ℝ) := 2*(v t-5*v (2*t)+4*v (4*t))
def F (t : ℝ) := 2*t*(v (2*t)-4*v (4*t))-u (2*t)+2*u (4*t)

variable {P : ℝ} (hp : 0 < P)
include hp

theorem step_pos : 0 < step P := by unfold step; positivity

theorem dual_step : dual (step P) = 8*P ∧
    dual (2*step P) = 4*P ∧ dual (4*step P) = 2*P := by
  unfold dual step
  constructor
  · field_simp
    norm_num
  constructor <;> field_simp

omit hp in
theorem small_two (P : ℝ) : small P^2 = exp (-(4*P)) := by
  unfold small
  rw [← exp_natCast_mul]
  congr 1
  ring

omit hp in
theorem small_four (P : ℝ) : small P^4 = exp (-(8*P)) := by
  unfold small
  rw [← exp_natCast_mul]
  congr 1
  ring

theorem A_eq : A (step P) = P^2*numerator P/(2*π^2) := by
  obtain ⟨h₁,h₂,h₄⟩ := dual_step hp
  have ht := step_pos hp
  rw [A,v_modular _ ht,v_modular (2*step P) (by positivity),
    v_modular (4*step P) (by positivity),h₁,h₂,h₄,numerator,small_two,small_four]
  unfold v top step small
  rw [neg_mul]
  field_simp
  ring

theorem B_eq : B (step P) = P*denominator P/π^2 := by
  obtain ⟨h₁,h₂,h₄⟩ := dual_step hp
  have ht := step_pos hp
  rw [B,v_modular _ ht,v_modular (2*step P) (by positivity),
    v_modular (4*step P) (by positivity),h₁,h₂,h₄,denominator,small_two,small_four]
  unfold v bot step small
  rw [neg_mul]
  field_simp
  ring

end Quantitative.Lambert
#print axioms Quantitative.Lambert.A_eq
#print axioms Quantitative.Lambert.B_eq
