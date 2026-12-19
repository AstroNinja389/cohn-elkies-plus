import StrongZExpansion
import StrongArcPhase

noncomputable section
open Real
open Complex (I)
namespace Quantitative.Central

def cubicD (w : ℂ) := -I*C*w^2-4*C*q*w^3

theorem taylor_deriv (w : ℂ) : HasDerivAt (taylor C q) (cubicD w) w := by
  have hh := ((((hasDerivAt_pow 3 w).const_mul (-I*C)).div_const (3:ℂ))).sub
    ((hasDerivAt_pow 4 w).const_mul ((C:ℂ)*q))
  convert hh using 1
  · rfl
  unfold cubicD
  norm_num
  ring

theorem Z_deriv_bound {w : ℂ} (hw : ‖w‖ ≤ 0.005) : ‖deriv Z w‖ ≤ 0.8 := by
  have ht := Z_expansion hw
  have h₁ := norm_sub_norm_le (deriv Z w+I*(π/4:ℝ)) (-((↑(π^3/48:ℝ):ℂ)*w))
  have h₂ := norm_sub_norm_le (deriv Z w) (-(I*(π/4:ℝ)))
  rw [norm_neg,norm_mul,Complex.norm_of_nonneg (by positivity),sub_neg_eq_add] at h₁
  rw [norm_neg,norm_mul,Complex.norm_I,Complex.norm_of_nonneg (by positivity),sub_neg_eq_add] at h₂
  have hh : π^3/48 ≤ 0.65 := by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 3]
  linarith only [ht,h₁,h₂,mul_le_mul hh hw (norm_nonneg _) (by norm_num),
    pow_le_pow_left₀ (norm_nonneg _) hw 2,pi_lt_d6]

theorem derivative_error {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    ‖(r w-(↑(2/π:ℝ):ℂ))*deriv Z w - cubicD w‖ ≤ 0.1*‖w‖^4 := by
  have he : (r w-(↑(2/π:ℝ):ℂ))*deriv Z w - cubicD w =
      (r w-(↑(2/π:ℝ):ℂ)-(↑(π/24:ℝ):ℂ)*w^2)*deriv Z w +
      (↑(π/24:ℝ):ℂ)*w^2*(deriv Z w+I*(π/4:ℝ)+(↑(π^3/48:ℝ):ℂ)*w) := by
    unfold cubicD q C
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul (↑(π/24:ℝ):ℂ),Complex.norm_of_nonneg (by positivity),norm_pow]
  have h₁ := mul_le_mul (r_expansion hw) (Z_deriv_bound hw) (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right
    (show π/24 ≤ 0.132 by linarith [pi_lt_d2]) (sq_nonneg ‖w‖))
    (Z_expansion hw) (norm_nonneg _) (by positivity)
  linarith only [h₁,h₂,show 0 ≤ ‖w‖^4 by positivity]

end Quantitative.Central
#print axioms Quantitative.Central.taylor_deriv
#print axioms Quantitative.Central.derivative_error
