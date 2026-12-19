import StrongSlitAngles
import StrongSlitTips

noncomputable section
open Real
open Complex (I)
namespace Quantitative.Central

def Φ (v : ℂ) := I*(↑(1-A)*(zeta v) - zeta v^3/3)
def Q (v : ℂ) := correction q scale v (Φ v)

theorem W_half :
    W 0 * (↑(cos half)-↑(sin half)*I) = ↑(cos half)+↑(sin half)*I := by
  have hw : W 0 = Complex.exp (↑(α*π)*I) := by
    simp [W,ratio,div_self R_ne]
  have he : W 0 * Complex.exp (↑(-half)*I) = Complex.exp (↑half*I) := by
    rw [hw,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rw [show α*π + -half = half by unfold half; ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I] at he
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sin,
    cos_neg,sin_neg,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at he
  exact he

theorem zeta_zero : zeta 0 = -I*↑tip := by
  have hs : (↑(sin half):ℂ) ≠ 0 := by exact_mod_cast half_pos.ne'
  have ht : (W 0+1)*↑(sin half) = -I*↑(cos half)*(W 0-1) := by
    linear_combination I*W_half + ((W 0+1)*↑(sin half))*Complex.I_sq
  rw [zeta,ite_eq_right R_ne.symm,tip,Complex.ofReal_div,Complex.ofReal_mul (α*R),
    ← mul_div_assoc,div_eq_div_iff (sub_ne_zero.mpr (W_ne _)) hs]
  linear_combination (↑(α*R):ℂ)*ht

theorem Q_zero : Q 0 = ↑((1-A)*tip+tip^3/3 : ℝ) := by
  simp only [Q,correction,cubic,Φ,zeta_zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_div,sub_zero,one_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination ((I^2-1)*↑tip^3/3-↑(1-A)*↑tip)*Complex.I_sq

theorem Q_gain : 0.45348 ≤ (Q 0).re := by
  rw [Q_zero,Complex.ofReal_re]
  unfold A R α
  linarith only [tip_lower,pow_le_pow_left₀ (by norm_num) tip_lower 3]

end Quantitative.Central
#print axioms Quantitative.Central.Q_gain
