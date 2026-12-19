import StrongPhaseDrop
import StrongLineMirror

/-! The global horizontal comparison (17), including the removable
singularities at both ends of the vertical segment. -/
noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem Z_even {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    (fullZ (line y (-s))).re = (fullZ (line y s)).re := by
  rw [(upper_eq (line_strip hy _)).1,(upper_eq (line_strip hy _)).1,
    Z_mirror hy,Complex.conj_re]

theorem base_even {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    basePhase y (-s) = basePhase y s := by
  simp only [basePhase,horizontal,Complex.sub_re,Complex.re_ofReal_mul,Z_even hy s]
  rw [(upper_eq (line_strip hy _)).2,(upper_eq (line_strip hy _)).2,H_mirror hy]

theorem depth_cont {f : ℂ → ℂ} (h : Vertical f) (s : ℝ) :
    ContinuousOn (fun y => (f (line y s)).re) (Icc 0 2) :=
  fun y hy => (Complex.continuous_re.continuousAt.comp
    ((h.analytic _ (line_wall hy s)).continuousAt.comp (f := fun t => line t s) (x := y)
      (line_depth s).continuousAt)).continuousWithinAt

theorem phase_depth (s : ℝ) : ContinuousOn (fun y => basePhase y s) (Icc 0 2) := by
  simp only [basePhase,horizontal,Complex.sub_re,Complex.re_ofReal_mul]
  exact (depth_cont verticalH s).sub (axisR_cont.mul (depth_cont verticalZ s))

theorem global_drop {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) :
    basePhase y s-basePhase y 0 ≤ -0.008*y*min (s^2) 1 := by
  have hc : ContinuousOn (fun t => basePhase t s-basePhase t 0 -
      -0.008*t*min (s^2) 1) (Icc 0 2) :=
    ((phase_depth s).sub (phase_depth 0)).sub
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  apply sub_nonpos.mp
  refine extend_le hc ?_ hy
  intro t ht
  apply sub_nonpos.mpr
  rcases le_total 0 s with h | h
  · exact positive_drop ht h
  simpa only [base_even ht,neg_sq] using positive_drop ht (neg_nonneg.mpr h)

theorem Z_max {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) :
    (fullZ (line y s)).re ≤ z y := by
  apply sub_nonpos.mp
  refine extend_le ((depth_cont verticalZ s).sub z_cont) ?_ hy
  intro t ht
  apply sub_nonpos.mpr
  rcases le_total 0 s with h | h
  · simpa only [line_zero,z] using real_order ht le_rfl h
  simpa only [line_zero,z,Z_even ht] using real_order ht le_rfl (neg_nonneg.mpr h)

theorem Z_loss {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) :
    z y-(fullZ (line y s)).re ≤ 1.58*min (s^2) 1 := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.58)]
  have he := z_decreasing (left_mem_Icc.mpr (by norm_num)) hy hy.1
  rw [z_zero] at he
  exact le_min (by linarith only [real_gap hy s,sq_nonneg s])
    (by linarith only [he,pi_lt_d6,(full_diff (line_wall hy s)).2.2])

end Quantitative.Saddle
#print axioms Quantitative.Saddle.global_drop
#print axioms Quantitative.Saddle.Z_max
#print axioms Quantitative.Saddle.Z_loss
