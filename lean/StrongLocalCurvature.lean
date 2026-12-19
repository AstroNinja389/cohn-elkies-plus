import StrongLocalPhase

/-! Apply both Cauchy estimates to the error in the first derivative.
The linear part contributes −1/4 to the second derivative. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

def errorD (σ c : ℝ) (w : ℂ) := deriv (action σ c) w + (w-axis 2)/4

variable {σ c : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6)
include hσ hc

theorem error_diff {v : ℂ} (hv : ‖v-axis 2‖ < 0.001) :
    HasDerivAt (errorD σ c) (deriv (deriv (action σ c)) v+1/4) v :=
  (action_analytic hσ hc hv).deriv.differentiableAt.hasDerivAt.fun_add
    (((hasDerivAt_id' v).sub_const (axis 2)).div_const 4)

theorem error_disk {z : ℂ} (hz : ‖z-axis 2‖ ≤ 0.0002) :
    DiskEstimate (errorD σ c) z 0.0007 8e-6 := by
  have hh (v : ℂ) (hv : ‖v-z‖ ≤ 0.0007) : ‖v-axis 2‖ < 0.001 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub v z (axis 2),hz,hv]
  exact ⟨by norm_num,fun v hv => (error_diff hσ hc (hh v hv)).differentiableAt,
    fun v hv => (action_near hσ hc (hh v hv).le).2⟩

theorem curvature {z : ℂ} (hz : ‖z-axis 2‖ ≤ 0.0002) :
    -0.27 ≤ (deriv (deriv (action σ c)) z).re ∧
    (deriv (deriv (action σ c)) z).re ≤ -0.23 := by
  have hh := (Complex.abs_re_le_norm _).trans (error_disk hσ hc hz).first
  rw [(error_diff hσ hc (hz.trans_lt (by norm_num))).deriv,Complex.add_re,Complex.div_ofNat_re,
    Complex.one_re,abs_le] at hh
  constructor <;> linarith

theorem third_bound {z : ℂ} (hz : ‖z-axis 2‖ ≤ 0.0002) :
    ‖deriv (deriv (deriv (action σ c))) z‖ ≤ 33 := by
  have hh := (error_disk hσ hc hz).second
  have ht : ‖z-axis 2‖ < 0.001 := hz.trans_lt (by norm_num)
  have he : deriv (errorD σ c) =ᶠ[𝓝 z]
      (fun v => deriv (deriv (action σ c)) v+1/4) := by
    have hu : Continuous (fun v => ‖v-axis 2‖) := by fun_prop
    filter_upwards [hu.continuousAt.eventually (gt_mem_nhds ht)] with v hv
    exact (error_diff hσ hc hv).deriv
  rw [he.deriv_eq,((action_analytic hσ hc ht).deriv.deriv.differentiableAt.hasDerivAt.add_const
    ((1:ℂ)/4)).deriv] at hh
  exact hh.trans (by norm_num)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.curvature
#print axioms Quantitative.Saddle.third_bound
