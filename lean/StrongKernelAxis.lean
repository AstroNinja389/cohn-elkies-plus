import StrongKernelLower

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Quantitative.Central.Kernel

theorem regular_center' {w : ℂ} (hw : |w.re| < 4) : regular w := by
  intro t ht
  have hh : 4.645 ≤ t := ht.1
  constructor <;> left <;> rw [shift_re] <;> linarith [(abs_lt.mp hw).1,(abs_lt.mp hw).2]

theorem U_analytic {w : ℂ} (hw : |w.re| < 4 ∨ w ∈ wall) : AnalyticAt ℂ U w := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  rcases hw with h | h
  · have hc : Continuous (fun v : ℂ => |v.re|) := Complex.continuous_re.abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with v hv
    exact (U_deriv (regular_center' hv)).differentiableAt
  have hc : Continuous (fun v : ℂ => v.im-τ) := Complex.continuous_im.sub continuous_const
  have ht : w.im-τ ∈ Ioo (-4:ℝ) 0 := by
    constructor <;> unfold τ <;> linarith [h.1,h.2]
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.eventually_mem ht)] with v hv
  apply (U_deriv _).differentiableAt
  intro t _
  constructor <;> right <;> rw [shift_im] <;> exact hv

theorem U_speed {w : ℂ} {A B : ℝ} (ha : |w.re| ≤ A) (hu : A < 4) (hb : 0 < B)
    (hg : ∀ z : ℂ, 4.645-A ≤ |z.re| → B ≤ gap z) :
    ‖deriv U w‖ ≤ mass*(2*(1.571/(4*B))) := by
  have hw := regular_center' (ha.trans_lt hu)
  have he (z : ℂ) (h : admissible z) (hx : 4.645-A ≤ |z.re|) :
      ‖D z‖ ≤ 1.571/(4*B) := by
    rw [D_norm h]
    exact div_le_div₀ (by norm_num) (by unfold κ; linarith [pi_lt_d6]) (by positivity)
      (mul_le_mul_of_nonneg_left (hg _ hx) (by norm_num))
  have ht (t : ℝ) (h : t ∈ uIoc a b) : ‖both D w t‖ ≤ 2*(1.571/(4*B)) := by
    rw [uIoc_of_le ab.le] at h
    have hh := hw _ (Ioc_subset_Icc_self h)
    have hl : 4.645 < t := h.1
    rw [both,two_mul]
    refine (norm_add_le _ _).trans (add_le_add (he _ hh.1 ?_) (he _ hh.2 ?_))
    · rw [shift_re]; linarith [(abs_le.mp ha).2,neg_le_abs (w.re-t)]
    rw [shift_re]; linarith [(abs_le.mp ha).1,le_abs_self (w.re- -t)]
  have hp := sub_pos.mpr ab
  rw [(U_deriv hw).deriv,avg,norm_mul,Complex.norm_of_nonneg (div_pos mass_pos hp).le]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const ht)
    (div_pos mass_pos hp).le).trans_eq ?_
  rw [abs_of_pos hp]
  field_simp

theorem U_axis {w : ℂ} (hw : w.re = 0) : ‖deriv U w‖ ≤ 1.04e-7 := by
  have hh := U_speed (w := w) (A := 0) (B := 731) (by simp [hw]) (by norm_num)
    (by norm_num) (by simpa only [sub_zero] using fun z => @gap_center z)
  exact hh.trans (by norm_num [mass])

theorem U_tube {w : ℂ} (hw : |w.re| ≤ 1.5) : ‖deriv U w‖ ≤ 1.12e-6 := by
  have hh := U_speed hw (B := 68) (by norm_num) (by norm_num)
    (fun z hz => gap_tube (by linarith))
  exact hh.trans (by norm_num [mass])

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_axis
#print axioms Quantitative.Central.Kernel.U_tube
