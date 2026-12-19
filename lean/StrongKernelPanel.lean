import StrongKernelVertical

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem depth_angle {z : ℂ} (hy : z.im = -1/2-τ) :
    -sin (κ*z.im) ≤ 0.71 ∧ cos (κ*z.im) ≤ 0.708 := by
  have he : -(κ*z.im) = π/4+κ*τ := by rw [hy,κ]; ring
  have hp : 0 ≤ κ*τ := mul_nonneg κ_pos.le τ_pos.le
  have hs : κ*τ ≤ 1e-4 := by unfold κ τ; linarith [pi_lt_d6]
  have hr : √2/2 ≤ 0.708 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),sqrt_le_iff]
    norm_num
  rw [← sin_neg,← cos_neg (κ*z.im),he,sin_add,sin_pi_div_four,cos_pi_div_four]
  constructor
  · have hh := mul_le_mul_of_nonneg_left (cos_le_one (κ*τ)) (by positivity : 0 ≤ √2/2)
    have hl := mul_le_mul_of_nonneg_left ((sin_le hp).trans hs) (by positivity : 0 ≤ √2/2)
    linarith
  refine le_trans (cos_le_cos_of_nonneg_of_le_pi (x := π/4) (by positivity)
    (by linarith [pi_gt_d6]) (by linarith)) ?_
  rwa [cos_pi_div_four]

theorem k_depth {z : ℂ} (h : admissible z) (hy : z.im = -1/2-τ) : (k z).re ≤ 0.61 := by
  rw [k_re h,div_le_iff₀ (mul_pos (by norm_num) (gap_pos h))]
  obtain ⟨hl,hu⟩ := depth_angle hy
  unfold gap
  linarith [one_le_cosh (κ*z.re)]

theorem k_depth_far {z : ℂ} (h : admissible z) (hy : z.im = -1/2-τ) (hx : 0.545 ≤ |z.re|) :
    (k z).re ≤ 0.27 := by
  have hc := cosh_floor (x := κ*z.re) (r := 2.35) (c := 0.856)
    (by linarith [dist_scale hx (by norm_num)]) (by norm_num) (by norm_num) (by norm_num)
  rw [k_re h,div_le_iff₀ (mul_pos (by norm_num) (gap_pos h))]
  obtain ⟨hl,hu⟩ := depth_angle hy
  unfold gap
  linarith

theorem U_base (w : ℂ) (hw : w ∈ Rectangle.panel) (hy : w.im = -1/2) :
    1e6*(U w).re ≤ 62 := by
  have hh := panel_wall hw
  have hu : (U w).re ≤ mass*0.611 := by
    apply U_le (regular_wall hh)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_wall hh t ht
    have hl := k_depth h₁ (by rw [shift_im,hy])
    have hr := k_far h₂ (shifted_nonpos hh (-t)) (far_distance hw ht)
    rw [shift_im,hy,τ] at hr
    rw [both,Complex.add_re]
    linarith
  unfold mass at hu
  linarith

theorem U_far (w : ℂ) (hw : w ∈ Rectangle.panel) (hy : w.im = -1/2) (hx : 5.2 ≤ w.re) :
    1e6*(U w).re ≤ 32 := by
  have hh := panel_wall hw
  have hu : (U w).re ≤ mass*0.271 := by
    apply U_le (regular_wall hh)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_wall hh t ht
    have hg : 0.545 ≤ |(shift w t).re| := by
      rw [shift_re]
      exact le_trans (by linarith [show t ≤ 4.655 from ht.2]) (le_abs_self _)
    have hl := k_depth_far h₁ (by rw [shift_im,hy]) hg
    have hr := k_far h₂ (shifted_nonpos hh (-t)) (far_distance hw ht)
    rw [shift_im,hy,τ] at hr
    rw [both,Complex.add_re]
    linarith
  unfold mass at hu
  linarith

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_base
#print axioms Quantitative.Central.Kernel.U_far
