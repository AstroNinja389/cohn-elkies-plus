import StrongLambertAxis

noncomputable section
open Real Function UpperHalfPlane EisensteinSeries ModularForm
open scoped MatrixGroups
namespace Quantitative.Lambert

def v (t : ℝ) := V (exp (-t))

theorem g2_eval (t : ℝ) (ht : 0 < t) :
    G2 (axis t ht) = Complex.ofReal (π^2 * (1/3-8*v t)) := by
  rw [G2_eq_tsum_cexp,riemannZeta_two,← tsum_pow_div_one_sub_eq_tsum_sigma
    (norm_exp_two_pi_I_lt_one (axis t ht)),axis_exp,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      (n:ℂ)^1 * (↑(exp (-t)):ℂ)^n / (1-(↑(exp (-t)):ℂ)^n))]
  unfold v V
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_tsum]
  unfold vTerm
  push_cast
  simp only [pow_one]
  ring

theorem g2_law (t : ℝ) (ht : 0 < t) :
    1/3-8*v t = -(4*π^2/t^2)*(1/3-8*v (dual t))+4/t := by
  have he := G2_S_transform (axis t ht)
  rw [axis_invert,g2_eval,g2_eval] at he
  apply mul_left_cancel₀ (show π^2 ≠ 0 by positivity)
  apply Complex.ofReal_injective
  rw [he]
  change ((↑(t/(2*π))*Complex.I)^2)⁻¹ * _ -
    -2*π*Complex.I/(↑(t/(2*π))*Complex.I) = _
  rw [mul_pow,Complex.I_sq]
  push_cast
  field_simp [Real.pi_ne_zero,ht.ne',Complex.I_ne_zero]
  ring

theorem v_modular (t : ℝ) (ht : 0 < t) :
    v t = 1/24 + π^2/(6*t^2) - 1/(2*t) - 4*π^2/t^2*v (dual t) := by
  linear_combination -1/8 * g2_law t ht

end Quantitative.Lambert
#print axioms Quantitative.Lambert.v_modular
