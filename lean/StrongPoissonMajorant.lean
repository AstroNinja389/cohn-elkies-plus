import StrongKernelLower

/-! The strip Poisson density is dominated by that of the half-plane.
This also gives control arbitrarily close to the translated boundary. -/
noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem sine_product {x : ℝ} (hx : 0 ≤ x) (hu : x < π) :
    x*sin x ≤ 2*(1-cos x) := by
  have hh : x/2 < π/2 := by linarith
  have hp := Real.cos_pos_of_mem_Ioo (x := x/2) ⟨by linarith [pi_pos],hh⟩
  have ht := Real.le_tan (show 0 ≤ x/2 by positivity) hh
  rw [tan_eq_sin_div_cos,le_div_iff₀ hp] at ht
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x/2 by positivity) (by linarith)
  have he := Real.sin_two_mul (x/2)
  have hc := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he hc
  rw [he,hc]
  linarith only [mul_le_mul_of_nonneg_right ht hs,Real.sin_sq_add_cos_sq (x/2)]

theorem poisson_scaled {u : ℝ} (hu : 0 ≤ u) (ht : u < π) (x : ℝ) :
    sin u*(x^2+u^2) ≤ 2*u*(cosh x-cos u) := by
  linarith only [mul_le_mul_of_nonneg_right (sin_le hu) (sq_nonneg x),
    mul_le_mul_of_nonneg_left (sine_product hu ht) hu,
    mul_le_mul_of_nonneg_left (Quantitative.Saddle.cosh_minor x) hu]

def P (d x : ℝ) := d/(x^2+d^2)

theorem half_plane {z : ℂ} {d : ℝ} (hd : 0 < d) (hu : d < 2)
    (hz : z.im = -d) : (k z).re ≤ P d z.re / π := by
  have h : admissible z := .inr ⟨by linarith,by linarith⟩
  have ht : κ*d < π := by unfold κ; nlinarith [pi_pos]
  have hh := poisson_scaled (mul_pos κ_pos hd).le ht (κ*z.re)
  rw [k_re h,hz,mul_neg,sin_neg,neg_neg,P,div_div,
    div_le_div_iff₀ (mul_pos (by norm_num) (gap_pos h)) (by positivity)]
  rw [gap,hz,mul_neg,cos_neg]
  apply le_of_mul_le_mul_left _ (show 0 < π/4 by positivity)
  unfold κ at *
  linarith only [hh]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.half_plane
