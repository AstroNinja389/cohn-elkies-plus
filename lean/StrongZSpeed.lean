import StrongZGap
import StrongPoleSlope

/-! Pass a two-point slope inequality to the limit before differentiating.
This avoids any termwise differentiation of the partial fraction series. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem leading_pole {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1) :
    0.13*(t-s) ≤ (term (line y s) 0).im - (term (line y t) 0).im := by
  have hh := Jfirst hs ht hu (a := 2+y) (by linarith [hy.1]) (by linarith [hy.2])
  rw [← neg_sub_neg (term (line y t) 0).im (term (line y s) 0).im,term_im,term_im,← mul_sub]
  norm_num [pole]
  rw [div_mul_eq_mul_div 4 π,le_div_iff₀ pi_pos]
  linarith only [hh,sub_nonneg.mpr ht,mul_le_mul_of_nonneg_right pi_lt_d6.le (sub_nonneg.mpr ht)]

theorem imag_gap {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1) :
    0.13*(t-s) ≤ (fullZ (line y s)).im - (fullZ (line y t)).im := by
  have hl := (Complex.continuous_im.continuousAt.tendsto.comp (line_sum hy s)).sub
    (Complex.continuous_im.continuousAt.tendsto.comp (line_sum hy t))
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Complex.im_sum,← Finset.sum_sub_distrib]
  exact (leading_pole hy hs ht hu).trans (Finset.single_le_sum
    (fun j _ => pole_rise hy hs ht hu j) (Finset.mem_range.mpr hn))

theorem line_re {f : ℂ → ℂ} {y s : ℝ} {a : ℂ}
    (h : HasDerivAt f a (line y s)) :
    HasDerivAt (fun t => (f (line y t)).re) a.re s := by
  rw [line_eq] at h
  have he := (h.comp (↑s:ℂ) ((hasDerivAt_id' (↑s:ℂ)).add_const (axis y))).real_of_complex
  simpa only [line_eq,mul_one,Function.comp_apply] using he

theorem imag_speed {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) (hu : s < 1) :
    0.13 ≤ -(deriv fullZ (line y s)).im := by
  have hd := line_re (((full_diff (line_wall (Ioo_subset_Icc_self hy) s)).1.hasDerivAt).const_mul I)
  simp only [Complex.I_mul_re] at hd
  have ht := hd.hasDerivWithinAt (s := Ioi s)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hu : ∀ᶠ t : ℝ in 𝓝 s, t < 1).filter_mono nhdsWithin_le_nhds] with t hs' hu'
  change s < t at hs'
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hs'),neg_sub_neg]
  exact imag_gap hy hs hs'.le hu'.le

end Quantitative.Saddle
#print axioms Quantitative.Saddle.imag_speed
