import StrongPolePair

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

theorem real_order_sum {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (n : ℕ) :
    4/π*((1+2/pole n)*changeR s t (pole n+y)) ≤
      ∑ j ∈ Finset.range (n+1), ((term (line y s) j).re-(term (line y t) j).re) := by
  induction n with
  | zero =>
    simp only [term_re,changeR]
    norm_num [pole]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ,term_re,term_re]
    have he := mul_le_mul_of_nonneg_left (cross_pair hy hs ht n) (by positivity : 0 ≤ 4/π)
    unfold changeR at *
    linarith only [ih,he]

theorem real_order {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) :
    (fullZ (line y t)).re ≤ (fullZ (line y s)).re := by
  apply le_of_tendsto_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (line_sum hy t))
    (Complex.continuous_re.continuousAt.tendsto.comp (line_sum hy s))
  filter_upwards with n
  simp only [Function.comp_apply,Complex.re_sum]
  rw [← sub_nonneg,← Finset.sum_sub_distrib]
  cases n with
  | zero => simp
  | succ n =>
    refine le_trans ?_ (real_order_sum hy hs ht n)
    exact mul_nonneg (by positivity) (mul_nonneg (pole_weights n).2.1
      (change_pos (by linarith [pole_min n,hy.1]) hs ht))

theorem real_speed {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) :
    (deriv fullZ (line y s)).re ≤ 0 := by
  have hd := line_re (full_diff (line_wall (Ioo_subset_Icc_self hy) s)).1.hasDerivAt
  have ht := hd.hasDerivWithinAt (s := Ioi s)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hs'
  change s < t at hs'
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (real_order hy hs hs'.le))
    (sub_nonneg.mpr hs'.le)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.real_order
#print axioms Quantitative.Saddle.real_speed
