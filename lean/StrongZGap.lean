import StrongPoleGap

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

theorem line_sum {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, term (line y s) j) atTop
      (𝓝 (fullZ (line y s))) := by
  have he : (line y s).im = -y := by simp [line_eq,axis_im]
  apply term_limit
  · change |(line y s).im| < 2
    rw [he,abs_neg,abs_of_pos hy.1]; exact hy.2
  exact fun hn => hy.1.ne (by rw [hn,Complex.zero_im] at he; linarith)

theorem real_gap_open {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    z y-(fullZ (line y s)).re ≤ 0.34*s^2 := by
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp (line_sum hy 0)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (line_sum hy s))
  rw [line_zero] at ht
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,Complex.re_sum,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun j _ => show (term (axis y) j).re -
    (term (line y s) j).re ≤ 8/π*s^2*(1/pole j^3) by simpa using term_gap hy s j)).trans ?_
  rw [← Finset.mul_sum,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (pole_scale n) (sq_nonneg _)

theorem extend_le {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Icc 0 2))
    (h : ∀ y ∈ Ioo (0:ℝ) 2, f y ≤ a) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : f y ≤ a := by
  have ht := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := a))
  have hs : Ioo (0:ℝ) 2 ⊆ Icc (0:ℝ) 2 ∩ f ⁻¹' Iic a :=
    fun x hx => ⟨Ioo_subset_Icc_self hx,h x hx⟩
  have he := closure_minimal hs ht
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 2)] at he
  exact (he hy).2

theorem line_depth (s : ℝ) : Continuous (fun t => line t s) := by
  unfold line Path.xy
  fun_prop

theorem real_gap {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) :
    z y-(fullZ (line y s)).re ≤ 0.34*s^2 := by
  have hh : ContinuousOn (fun t => (fullZ (line t s)).re) (Icc 0 2) := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp
      ((full_diff (line_wall hx s)).1.continuousAt.comp (f := fun t => line t s) (x := x)
        (line_depth s).continuousAt)).continuousWithinAt
  exact extend_le (z_cont.sub hh) (fun _ hx => real_gap_open hx s) hy

end Quantitative.Saddle
#print axioms Quantitative.Saddle.real_gap
