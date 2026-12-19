import StrongAxisValue

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem axis_cont : Continuous axis := by unfold axis; fun_prop

theorem axis_wall {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : axis y ∈ wall := by
  change -2 ≤ (axis y).im ∧ (axis y).im ≤ 0
  rw [axis_im]
  constructor <;> linarith [hy.1,hy.2]

theorem dual_axis (y : ℝ) : dual (axis y) = axis (2-y) := by
  unfold dual axis; push_cast; ring

theorem full_analytic {w : ℂ} (hw : w ∈ wall) :
    AnalyticAt ℂ fullZ w ∧ AnalyticAt ℂ fullH w := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt,
    Complex.analyticAt_iff_eventually_differentiableAt,← eventually_and]
  rcases le_total (-1) w.im with hy | hy
  · filter_upwards [strip_domain.isOpen.eventually_mem (upper_strip hw hy)] with v hv
    have hh := strip_domain.isOpen.eventually_mem hv
    exact ⟨(Z_diff hv).congr_of_eventuallyEq (hh.mono fun _ hx => (upper_eq hx).1),
      (H_deriv hv).differentiableAt.congr_of_eventuallyEq (hh.mono fun _ hx => (upper_eq hx).2)⟩
  filter_upwards [(dual_deriv w).continuousAt.eventually
    (strip_domain.isOpen.eventually_mem (lower_strip hw hy))] with v hv
  have hd := (dual_deriv v).differentiableAt
  have he := hd.continuousAt.eventually (strip_domain.isOpen.eventually_mem hv)
  have hz := (Z_diff hv).comp v hd
  have hl := hz.clog (Complex.mem_slitPlane_iff.mpr (.inl (Z_pos hv)))
  exact ⟨(hz.inv (Z_ne hv)).congr_of_eventuallyEq (he.mono fun _ hx => (lower_eq hx).1),
    (((H_deriv hv).differentiableAt.comp v hd).sub hl).congr_of_eventuallyEq
      (he.mono fun _ hx => (lower_eq hx).2)⟩

theorem axisR_two : axisR 2 = 0 := by
  have he : (k:ℂ)*axis 2 = -(↑π/2*I) := by unfold k axis; push_cast; ring
  have hn : (↑π/2*I:ℂ) ≠ 0 := mul_ne_zero (div_ne_zero (by exact_mod_cast pi_pos.ne')
    two_ne_zero) Complex.I_ne_zero
  rw [axisR,r,he,F,ite_eq_right (neg_ne_zero.mpr hn),Complex.cosh_neg,Complex.cosh_mul_I,
    Complex.cos_pi_div_two,mul_zero,zero_div,mul_zero,Complex.zero_re]

theorem axisR_cont : ContinuousOn axisR (Icc 0 2) := by
  intro y hy
  have hh : ContinuousAt r (axis y) := by
    rcases hy.2.eq_or_lt with he | he
    · subst y
      have ht : (k:ℂ)*axis 2 = -(↑π/2*I) := by unfold k axis; push_cast; ring
      have hn : (k:ℂ)*axis 2 ≠ 0 := by
        rw [ht]
        exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (by exact_mod_cast pi_pos.ne')
          two_ne_zero) Complex.I_ne_zero)
      have hd : Complex.sinh (k*axis 2) ≠ 0 := by
        rw [ht,Complex.sinh_neg,Complex.sinh_mul_I,Complex.sin_pi_div_two,one_mul]
        exact neg_ne_zero.mpr Complex.I_ne_zero
      have hf : ContinuousAt F (k*axis 2) := by
        have hc : ContinuousAt (fun x => x*Complex.cosh x/Complex.sinh x) (k*axis 2) := by
          fun_prop (disch := assumption)
        exact hc.congr ((eventually_ne_nhds hn).mono fun _ hz => by simp [F,hz])
      exact (hf.comp (f := fun z : ℂ => k*z) (x := axis 2) (by fun_prop)).const_mul _
    exact (r_diff (axis_strip (by rwa [abs_of_nonneg hy.1]))).continuousAt
  exact (Complex.continuous_re.continuousAt.comp (hh.comp axis_cont.continuousAt)).continuousWithinAt

end Quantitative.Saddle
#print axioms Quantitative.Saddle.full_analytic
#print axioms Quantitative.Saddle.axisR_cont
