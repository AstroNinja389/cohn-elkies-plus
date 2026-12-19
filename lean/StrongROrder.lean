import StrongRBounds

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

theorem r_order {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    axisR y ≤ (r (line y s)).re := by
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (r_limit hy 0)
  rw [line_zero] at hh
  apply le_of_tendsto_of_tendsto hh
    (Complex.continuous_re.continuousAt.tendsto.comp (r_limit hy s))
  filter_upwards with n
  simp only [Function.comp_apply,Complex.add_re,Complex.re_ofReal_mul,Complex.re_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    by simpa only [line_zero] using r_term_re hy s j) (by positivity))

theorem r_im_nonpos {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s : ℝ} (hs : 0 ≤ s) :
    (r (line y s)).im ≤ 0 := by
  apply le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (r_limit hy s))
  filter_upwards with n
  simp only [Function.comp_apply,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,
    Complex.im_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Finset.sum_nonpos fun j _ => neg_nonneg.mp (r_term_im hy hs j))

theorem r_im_gap {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    0.13*s*y ≤ -(r (line y s)).im := by
  apply ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (r_limit hy s)).neg
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,
    Complex.im_sum,← mul_neg,← Finset.sum_neg_distrib]
  exact (r_term_first hy hs ht).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun j _ => r_term_im hy hs j) (Finset.mem_range.mpr hn)) (by positivity))

end Quantitative.Saddle
#print axioms Quantitative.Saddle.r_order
#print axioms Quantitative.Saddle.r_im_gap
