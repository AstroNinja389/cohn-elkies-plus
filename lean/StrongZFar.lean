import StrongZOrder

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem cosh_far {w : ℂ} (hs : 4 ≤ |w.re|) :
    |w.re|^2/4 ≤ ‖Complex.cosh (k*w)‖^2 ∧ ‖Complex.tanh (k*w)‖ ≤ 2 := by
  have he := norm_sub_norm_le ((Complex.sinh (k*w))^2) ((Complex.cosh (k*w))^2)
  rw [norm_pow,norm_pow,norm_sub_rev,Complex.cosh_sq_sub_sinh_sq,norm_one] at he
  have hl := sinh_norm (k*w)
  rw [Complex.re_ofReal_mul,abs_mul,abs_of_pos k_pos] at hl
  have hu : 0.75*|w.re| ≤ ‖Complex.sinh (k*w)‖ :=
    (mul_le_mul_of_nonneg_right (show 0.75 ≤ k by unfold k; linarith [pi_gt_three]) (abs_nonneg _)).trans hl
  have hp : |w.re|^2/4 ≤ ‖Complex.cosh (k*w)‖^2 := by
    nlinarith only [he,pow_le_pow_left₀ (by positivity) hu 2,pow_le_pow_left₀ (by norm_num) hs 2]
  have hc : 0 < ‖Complex.cosh (k*w)‖ := by nlinarith [norm_nonneg (Complex.cosh (k*w))]
  refine ⟨hp,?_⟩
  rw [Complex.tanh_eq_sinh_div_cosh,norm_div,div_le_iff₀ hc]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

theorem Z_far_formula {w : ℂ} (hw : w ∈ strip) (hn : w ≠ 0) :
    deriv fullZ w = -2/w^2 * Complex.tanh (k*w) +
      (2/w-I)*(1/Complex.cosh (k*w)^2*k) := by
  have he : HasDerivAt (fun z : ℂ => k*z) (k:ℂ) w := by
    simpa using (hasDerivAt_id' w).const_mul (k:ℂ)
  have ht := (tanh_deriv (kw_im hw)).comp w he
  have hd := (((hasDerivAt_const w (2:ℂ)).fun_div (hasDerivAt_id' w) hn).sub_const I).fun_mul ht
  have hz : fullZ =ᶠ[𝓝 w] (fun z : ℂ => (2/z-I)*Complex.tanh (k*z)) := by
    filter_upwards [eventually_ne_nhds hn,strip_domain.isOpen.eventually_mem hw] with z h h'
    rw [(upper_eq h').1,Z_explicit h]
  simpa only [zero_mul,mul_one,zero_sub,Function.comp_apply] using (hd.congr_of_eventuallyEq hz).deriv

end Quantitative.Saddle
#print axioms Quantitative.Saddle.cosh_far
#print axioms Quantitative.Saddle.Z_far_formula
