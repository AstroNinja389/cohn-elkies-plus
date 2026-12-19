import StrongStripPrimitive

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

variable {H : ℂ → ℂ} in
theorem Primitive.lower_expansion (h : Primitive H) {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    (H w).re-log (π/2)+1-2*(Z w).re/π ≥ (taylor C q w).re - 0.020*‖w‖^5 := by
  let g (z : ℂ) := H z - (↑(2/π:ℝ):ℂ)*Z z - taylor C q z
  have hd (z : ℂ) (hz : ‖z‖ ≤ 0.005) :
      DifferentiableAt ℂ g z ∧ ‖deriv g z‖ ≤ 0.1*‖z‖^4 := by
    have hh : HasDerivAt g ((r z-(↑(2/π:ℝ):ℂ))*deriv Z z-cubicD z) z := by
      rw [sub_mul]
      exact ((h.diff z hz).sub (((Z_deriv hz).differentiableAt.hasDerivAt).const_mul
        (↑(2/π:ℝ):ℂ))).sub (taylor_deriv z)
    exact ⟨hh.differentiableAt,hh.deriv.symm ▸ derivative_error hz⟩
  have he := radial_remainder (g := fun z => -g z) hw (by
    intro z hz
    obtain ⟨hl,hu⟩ := hd _ hz
    exact ⟨hl.neg,by change ‖deriv (-g) z‖ ≤ _; rw [hl.hasDerivAt.neg.deriv,norm_neg]; exact hu⟩)
  rw [Complex.neg_re,Complex.neg_re] at he
  have hz : (Z 0).re = π/2 := by
    simpa [curve,Complex.div_ofNat_re] using congrArg Complex.re (Z_line 0)
  have ht : taylor C q 0 = 0 := by simp [taylor]
  unfold g at he
  rw [ht,sub_zero,Complex.sub_re,Complex.sub_re,Complex.sub_re,h.origin,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,hz,show (2/π)*(π/2) = 1 by field_simp,
    show 2/π*(Z w).re = 2*(Z w).re/π by ring] at he
  linarith only [he]

def axis (y : ℝ) : ℂ := -I*↑y

theorem axis_norm {y : ℝ} (hy : 0 ≤ y) : ‖axis y‖ = y := by
  rw [axis,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_of_nonneg hy]

theorem axis_im (y : ℝ) : (axis y).im = -y := by simp [axis]

theorem taylor_axis (y : ℝ) : (taylor C q (axis y)).re = C*y^3/3-C*q*y^4 := by
  have he : taylor C q (axis y) = ↑(C*y^3/3-C*q*y^4:ℝ) := by
    unfold taylor axis
    push_cast
    linear_combination ((C:ℂ)*y^3/3-C*q*y^4)*(I^2-1)*Complex.I_sq
  rw [he,Complex.ofReal_re]

theorem H_axis {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.005) :
    0 ≤ (H (axis y)).re-log (π/2)+1-2*(Z (axis y)).re/π := by
  have hh := H_primitive.lower_expansion (w := axis y) (by rwa [axis_norm hy])
  rw [axis_norm hy,taylor_axis] at hh
  have hc : C*q ≤ 0.022 := by
    exact (mul_le_mul C_bounds.2 q_bounds.2 q_bounds.1 (by norm_num)).trans (by norm_num)
  refine le_trans ?_ hh
  have hn : 0 ≤ C/3-C*q*y-0.020*y^2 := by
    linarith only [C_bounds.1,mul_le_mul hc hu hy (by norm_num),pow_le_pow_left₀ hy hu 2]
  linarith only [mul_nonneg hn (pow_nonneg hy 3)]

theorem r_axis {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.005) :
    |(r (axis y)).re-2/π+π/24*y^2| ≤ 0.007*y^4 := by
  have hh := (Complex.abs_re_le_norm _).trans (r_expansion (w := axis y) (by rwa [axis_norm hy]))
  have he : axis y^2 = -↑(y^2:ℝ) := by
    rw [axis,mul_pow,neg_sq,Complex.I_sq,neg_one_mul,Complex.ofReal_pow]
  rwa [he,axis_norm hy,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,
    Complex.re_ofReal_mul,Complex.neg_re,Complex.ofReal_re,mul_neg,sub_neg_eq_add] at hh

theorem Z_axis {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.005) :
    |(deriv Z (axis y)).im+π/4-π^3/48*y| ≤ 0.50*y^2 := by
  have hh := (Complex.abs_im_le_norm _).trans (Z_expansion (w := axis y) (by rwa [axis_norm hy]))
  rwa [axis_norm hy,Complex.add_im,Complex.add_im,Complex.I_mul_im,Complex.ofReal_re,
    Complex.im_ofReal_mul,axis_im,mul_neg,← sub_eq_add_neg] at hh

end Quantitative.Central
#print axioms Quantitative.Central.H_axis
#print axioms Quantitative.Central.r_axis
#print axioms Quantitative.Central.Z_axis
