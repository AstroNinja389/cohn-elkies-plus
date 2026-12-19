import StrongScaledDual

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem norm_above {z v : ℂ} (hv : v.re = 0) (hy : v.im ≤ 0) (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖z-v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,hv,sub_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz hy]

theorem scaled_safe {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Icc (0:ℝ) 2)
    {w : ℂ} (hw : ‖w-axis y‖ ≤ 0.0014) :
    (argQ σ w).im < 0 ∨ ‖argQ σ w‖ < R := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have he : (argQ σ (axis y)).re = 0 := by rw [(arg_parts _ _).1]; simp [axis]
  have hh := norm_above he (arg_neg hσ (axis_wall hy).1).le (le_of_not_gt hn)
  have ht : argQ σ w-argQ σ (axis y) = -(w-axis y)/scale := by
    unfold argQ offset dual
    ring
  rw [ht,norm_div,norm_neg,Complex.norm_of_nonneg scale_pos.le] at hh
  refine hh.trans_lt ((div_lt_iff₀ scale_pos).mpr ?_)
  exact hw.trans_lt (lt_of_lt_of_le (by norm_num [R])
    (mul_le_mul_of_nonneg_left Central.scale_bounds.1 R_pos.le))

theorem scaled_disk {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Icc (0:ℝ) 2) {z : ℂ}
    (hz : ‖z-axis y‖ ≤ 0.0005) : DiskEstimate (scaledQ σ) z 0.0009 5.28e-10 := by
  have hh (w : ℂ) (hw : ‖w-z‖ ≤ 0.0009) : ‖w-axis y‖ ≤ 0.0014 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub w z (axis y),hz,hw]
  exact ⟨by norm_num,fun w hw => scaled_diff (scaled_safe hσ hy (hh w hw)),
    fun w hw => scaled_value (scaled_safe hσ hy (hh w hw))⟩

theorem scaled_deep {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : -1 ≤ z.im) :
    DiskEstimate (scaledQ σ) z 1 5.28e-10 := by
  have hh (w : ℂ) (hw : ‖w-z‖ ≤ 1) : (argQ σ w).im < 0 := by
    have ht := (Complex.abs_im_le_norm _).trans hw
    rw [Complex.sub_im,abs_le] at ht
    exact arg_neg hσ (by linarith)
  exact ⟨one_pos,fun w hw => scaled_diff (.inl (hh w hw)),
    fun w hw => scaled_value (.inl (hh w hw))⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.scaled_disk
#print axioms Quantitative.Saddle.scaled_deep
