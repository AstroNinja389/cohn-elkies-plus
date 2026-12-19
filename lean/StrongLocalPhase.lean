import StrongLocalDual

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

def action (σ c : ℝ) (w : ℂ) := fullH w+mainDual σ w-(c:ℂ)*fullZ w

variable {σ c : ℝ} (hσ : 0 < σ)
include hσ

theorem action_vertical (c : ℝ) : Vertical (action σ c) := by
  have hh := verticalH.add (main_vertical hσ)
  constructor
  · intro w hw
    exact (hh.analytic _ hw).sub (analyticAt_const.mul (verticalZ.analytic _ hw))
  intro y hy
  rw [action,Complex.sub_im,Complex.add_im,Complex.im_ofReal_mul,
    verticalH.real y hy,(main_vertical hσ).real y hy,verticalZ.real y hy]
  ring

theorem action_slope (c : ℝ) :
    (deriv (action σ c) (axis 2)).im = vSlope σ 2-c*dz 2 := by
  have hw := axis_wall (by norm_num : (2:ℝ) ∈ Icc 0 2)
  have he := ((full_diff hw).2.1.hasDerivAt.fun_add
    ((main_vertical hσ).analytic _ hw).differentiableAt.hasDerivAt).fun_sub
    ((full_diff hw).1.hasDerivAt.const_mul (c:ℂ))
  rw [show deriv (action σ c) (axis 2) = _ from he.deriv,Complex.sub_im,
    Complex.add_im,H_deriv_im (by norm_num),axisR_two,zero_mul,zero_add,Complex.im_ofReal_mul]
  rfl

theorem action_near (hc : |c| ≤ 5e-6) {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) :
    DifferentiableAt ℂ (action σ c) w ∧
    ‖deriv (action σ c) w+(w-axis 2)/4‖ ≤ 8e-6 := by
  obtain ⟨hl,hu⟩ := lower_bounds hw
  obtain ⟨h₁,h₂⟩ := lower_diff (lower_near hw)
  obtain ⟨hm,ht⟩ := near_dual_diff hσ hw
  have hd := (h₁.differentiableAt.hasDerivAt.fun_add hm.hasDerivAt).fun_sub
    (h₂.differentiableAt.hasDerivAt.const_mul (c:ℂ))
  refine ⟨hd.differentiableAt,?_⟩
  have he : deriv (action σ c) w+(w-axis 2)/4 =
      (deriv fullH w+(w-axis 2)/4)+deriv (mainDual σ) w-c*deriv fullZ w := by
    rw [show deriv (action σ c) w = _ from hd.deriv]; ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [hl,ht,mul_le_mul hc hu (norm_nonneg _) (by norm_num)]

theorem action_analytic (hc : |c| ≤ 5e-6) {w : ℂ} (hw : ‖w-axis 2‖ < 0.001) :
    AnalyticAt ℂ (action σ c) w := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hh : Continuous (fun v => ‖v-axis 2‖) := by fun_prop
  filter_upwards [hh.continuousAt.eventually (gt_mem_nhds hw)] with v hv
  exact (action_near hσ hc hv.le).1

end Quantitative.Saddle
#print axioms Quantitative.Saddle.action_slope
#print axioms Quantitative.Saddle.action_near
