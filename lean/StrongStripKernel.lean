import StrongClosedStrip

/-! A strip kernel with poles translated just above the top boundary.
Integrating the translated kernel against two short intervals avoids
a second convolution in the construction of the background potential. -/
noncomputable section
open Real Set
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central.Kernel

def a : ℝ := 4.645
def b : ℝ := 4.655
def mass : ℝ := 0.0000967
def τ : ℝ := 1e-50
def κ : ℝ := π/2
def wave (z : ℂ) := Complex.exp (κ*z)
def k (z : ℂ) := -I/4 * ((wave z+1)/(wave z-1))
def gap (z : ℂ) := cosh (κ*z.re)-cos (κ*z.im)
def admissible (z : ℂ) := z.re ≠ 0 ∨ (-4 < z.im ∧ z.im < 0)

theorem κ_pos : 0 < κ := by unfold κ; positivity
theorem τ_pos : 0 < τ := by norm_num [τ]
theorem ab : a < b := by norm_num [a,b]
theorem mass_pos : 0 < mass := by norm_num [mass]

theorem wave_ne {z : ℂ} (h : admissible z) : wave z ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hr := congrArg Complex.re hn
  have hi := congrArg Complex.im hn
  norm_num [Complex.mul_re,Complex.mul_im] at hr hi
  have hx := hr.resolve_left κ_pos.ne'
  obtain ⟨hl,hu⟩ := h.resolve_left (not_not.mpr hx)
  unfold κ at hi
  rcases le_or_gt 0 n with h | h
  · have hh : (0:ℝ) ≤ n := by exact_mod_cast h
    nlinarith [pi_pos]
  have hh : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  nlinarith [pi_pos]

theorem wave_parts (z : ℂ) :
    (wave z).re = exp (κ*z.re)*cos (κ*z.im) ∧ (wave z).im = exp (κ*z.re)*sin (κ*z.im) := by
  simp [wave,Complex.exp_re,Complex.exp_im]

theorem wave_norm (z : ℂ) : ‖wave z‖ = exp (κ*z.re) := by
  rw [wave,Complex.norm_exp,Complex.re_ofReal_mul]

theorem den_eq (z : ℂ) : Complex.normSq (wave z-1) = 2*exp (κ*z.re)*gap z := by
  rw [Complex.normSq_sub,map_one,map_one,mul_one,Complex.normSq_eq_norm_sq,wave_norm,(wave_parts z).1,
    gap,Real.cosh_eq,Real.exp_neg]
  have hp := (exp_pos (κ*z.re)).ne'
  field_simp

theorem gap_pos {z : ℂ} (h : admissible z) : 0 < gap z := by
  have hh := Complex.normSq_pos.mpr (sub_ne_zero.mpr (wave_ne h))
  rw [den_eq] at hh
  exact pos_of_mul_pos_right hh (by positivity)

theorem k_re {z : ℂ} (h : admissible z) :
    (k z).re = -sin (κ*z.im)/(4*gap z) := by
  have hn := (gap_pos h).ne'
  rw [k,neg_div,neg_mul,div_mul_eq_mul_div,Complex.neg_re,Complex.div_ofNat_re,
    Complex.I_mul_re,neg_div,neg_neg,Complex.div_im,den_eq,Complex.add_im,Complex.add_re,Complex.sub_im,
    Complex.sub_re,Complex.one_re,Complex.one_im,(wave_parts z).2]
  have hp := (exp_pos (κ*z.re)).ne'
  field_simp
  ring

theorem k_reflect (z : ℂ) : k (-conj z) = conj (k z) := by
  have he : wave (-conj z) = (conj (wave z))⁻¹ := by
    rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,mul_neg,Complex.exp_neg]
  have hn : conj (wave z) ≠ 0 := by
    rw [wave,← Complex.exp_conj]
    exact Complex.exp_ne_zero _
  rw [k,k,he,map_mul,map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat,map_div₀,
    map_add,map_sub,map_one]
  conv_rhs =>
    rw [← div_div_div_cancel_right₀ hn (conj (wave z)+1) (conj (wave z)-1),
      add_div,sub_div,div_self hn,one_div,add_comm (1:ℂ)]
  rw [show (conj (wave z))⁻¹-1 = -(1-(conj (wave z))⁻¹) by ring,div_neg_eq_neg_div,
    neg_div,neg_mul_neg]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.k_re
#print axioms Quantitative.Central.Kernel.k_reflect
