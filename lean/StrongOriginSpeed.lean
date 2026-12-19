import StrongQDerivative

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem Q_cont_deriv : ContinuousAt (deriv Q) 0 := by
  have hh : AnalyticAt ℂ Q 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hc : Continuous (fun t : ℂ => |t.re|) := Complex.continuous_re.abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (by simpa using R_pos : |(0:ℂ).re| < R))] with v hv
    exact Q_diff (.inr hv)
  exact hh.deriv.continuousAt

theorem arg_two (σ : ℝ) : argQ σ (axis 2) = -I*σ := by
  rw [argQ,dual_axis,sub_self]; simp [axis,offset]

theorem scaled_two {σ : ℝ} (hσ : 0 < σ) :
    ‖deriv (scaledQ σ) (axis 2)‖ = Central.J*‖deriv Q (-I*σ)‖ := by
  have hd : HasDerivAt (argQ σ) (-1/scale) (axis 2) :=
    ((dual_deriv _).div_const _).sub_const _
  have hx := Q_diff (.inl (arg_neg hσ (axis_wall (by norm_num : (2:ℝ) ∈ Icc 0 2)).1).ne)
  have he := (hx.hasDerivAt.comp (axis 2) hd).const_mul (Central.height:ℂ)
  have hh : 0 ≤ Central.height := by linarith [height_bounds.1]
  rw [show deriv (scaledQ σ) (axis 2) = _ from he.deriv,arg_two,
    norm_mul,Complex.norm_of_nonneg hh,norm_mul,norm_div,norm_neg,norm_one,
    Complex.norm_of_nonneg scale_pos.le,Central.height]
  field_simp [scale_pos.ne']

theorem origin_speed : ∀ᶠ σ : ℝ in 𝓝[>] 0, |vSlope σ 2| ≤ 1.6e-7 := by
  have hc : ContinuousAt (fun t : ℝ => ‖deriv Q (-I*t)‖) 0 := by
    have hh : ContinuousAt (deriv Q) (-I*↑(0:ℝ)) := by simpa using Q_cont_deriv
    exact (hh.comp (f := fun t : ℝ => -I*t) (by fun_prop)).norm
  have ht := hc.eventually (gt_mem_nhds (by simpa using Q_deriv_small :
    ‖deriv Q (-I*↑(0:ℝ))‖ < 0.55))
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with σ hσ hh
  have hm := (Complex.abs_im_le_norm _).trans (scaled_two hσ).le
  have hu := (Complex.abs_im_le_norm _).trans (dual_slope 2)
  rw [vSlope,dual_speed hσ (by norm_num),sub_self,mul_zero,sub_zero]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_of_pos (show 0 < β by norm_num [β])]
  unfold Central.J at hm
  unfold β
  linarith only [hm,hu,hh]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.origin_speed
