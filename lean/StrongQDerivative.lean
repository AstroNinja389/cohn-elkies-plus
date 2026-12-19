import StrongZetaDerivative

noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

def firstQ := (1-A+tip^2)*zSlope-1-3*q*scale*((1-A)*tip+tip^3/3)

theorem Phi_zero : Φ 0 = ↑((1-A)*tip+tip^3/3:ℝ) := by
  simpa [Q,correction,cubic] using Q_zero

theorem Phi_d : HasDerivAt Φ (I*↑((1-A+tip^2)*zSlope:ℝ)) 0 := by
  have he := ((zeta_d.const_mul (↑(1-A):ℂ)).fun_sub
    ((zeta_d.fun_pow 3).div_const 3)).const_mul I
  convert he using 1
  · rfl
  rw [zeta_zero]
  norm_num [mul_pow,Complex.I_sq]
  ring

theorem cubic_d : HasDerivAt cubic I 0 := by
  have hi := hasDerivAt_id' (0:ℂ)
  have he := (hi.fun_sub ((hi.fun_pow 3).div_const 3)).const_mul I
  convert he using 1
  · rfl
  norm_num

theorem Q_d : HasDerivAt Q (I*↑firstQ) 0 := by
  have he := (((hasDerivAt_id' (0:ℂ)).const_mul (3*I*q*scale)).const_sub 1).fun_mul
    (Phi_d.fun_sub cubic_d)
  convert he using 1
  · rfl
  rw [Phi_zero,firstQ,cubic]
  push_cast
  ring

theorem tip_upper : tip ≤ 0.8 := by
  have hh : cos half ≤ sin half := by
    rw [← cos_pi_div_two_sub]
    apply cos_le_cos_of_nonneg_of_le_pi <;> unfold half α <;> linarith [pi_pos]
  rw [tip,div_le_iff₀ half_pos]
  unfold α R
  linarith [half_pos]

theorem Q_deriv_small : ‖deriv Q 0‖ < 0.55 := by
  have ht := tip_lower
  have hu := tip_upper
  have hp : 0 ≤ tip := by linarith
  have h₁ : 0.51 ≤ zSlope ∧ zSlope ≤ 0.63 := by
    unfold zSlope α R
    norm_num
    constructor <;> linarith [pow_le_pow_left₀ (by norm_num) ht 2,pow_le_pow_left₀ hp hu 2]
  have h₂ : 0.97 ≤ 1-A+tip^2 ∧ 1-A+tip^2 ≤ 1.2 := by
    unfold A α R
    constructor <;> linarith [pow_le_pow_left₀ (by norm_num) ht 2,pow_le_pow_left₀ hp hu 2]
  have h₃ : 0 ≤ (1-A)*tip+tip^3/3 ∧ (1-A)*tip+tip^3/3 ≤ 1 := by
    unfold A α R
    constructor <;> linarith [pow_nonneg hp 3,pow_le_pow_left₀ hp hu 3]
  have he := mul_le_mul q_bounds.2 scale_bounds.2 scale_pos.le (by norm_num)
  have hh := mul_le_mul he h₃.2 h₃.1 (by norm_num)
  rw [Q_d.deriv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_lt,firstQ]
  constructor
  · linarith only [hh,mul_le_mul h₂.1 h₁.1 (by norm_num) (by linarith [h₂.1])]
  linarith only [mul_le_mul h₂.2 h₁.2 (by linarith [h₁.1]) (by norm_num),
    mul_nonneg (mul_nonneg q_bounds.1 scale_pos.le) h₃.1]

end Quantitative.Central
#print axioms Quantitative.Central.Q_d
#print axioms Quantitative.Central.Q_deriv_small
