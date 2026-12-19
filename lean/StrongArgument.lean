import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Real
namespace Quantitative.Rectangle

theorem arg_lower {z : ℂ} (hi : 0 ≤ z.im) (hz : ‖z‖ ≤ 2) :
    z.im / 2 ≤ z.arg := by
  have ha := Complex.arg_nonneg_iff.mpr hi
  have h₀ := mul_le_mul_of_nonneg_left (sin_le ha) (norm_nonneg z)
  rw [Complex.norm_mul_sin_arg] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_right hz ha]

theorem arg_upper {z : ℂ} (hi : 0 ≤ z.im) (hz : 0 < z.re) :
    z.arg ≤ z.im/z.re := by
  rw [← Complex.tan_arg]
  exact le_tan (Complex.arg_nonneg_iff.mpr hi)
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz))

theorem arg_unit {θ : ℝ} (h : 0 ≤ θ) (hu : θ < π) :
    Complex.arg (1+Complex.exp (θ*Complex.I)) = θ/2 := by
  have hc : 0 < cos (θ/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : 1+Complex.exp (θ*Complex.I) =
      (↑(2*cos (θ/2)) : ℂ) * (Complex.cos ↑(θ/2)+Complex.sin ↑(θ/2)*Complex.I) := by
    rw [Complex.cos_add_sin_I]
    apply Complex.ext
    · rw [Complex.add_re,Complex.one_re,Complex.exp_ofReal_mul_I_re,
        Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
      linarith only [show cos θ = 2*cos (θ/2)^2-1 by
        simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (θ/2)]
    · rw [Complex.add_im,Complex.one_im,Complex.exp_ofReal_mul_I_im,
        Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
      linarith only [show sin θ = 2*sin (θ/2)*cos (θ/2) by
        simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using sin_two_mul (θ/2)]
  rw [he]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith,by linarith⟩

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.arg_lower
#print axioms Quantitative.Rectangle.arg_upper
#print axioms Quantitative.Rectangle.arg_unit
