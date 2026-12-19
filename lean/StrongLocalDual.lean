import StrongLowerDisk
import StrongOriginSpeed

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem near_re {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) : |w.re| ≤ 0.001 := by
  have hh := (Complex.abs_re_le_norm _).trans hw
  simpa [axis] using hh

theorem near_Q {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) :
    DiskEstimate (scaledQ σ) w 0.0004 5.28e-10 := by
  have hh (v : ℂ) (hv : ‖v-w‖ ≤ 0.0004) : ‖v-axis 2‖ ≤ 0.0014 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub v w (axis 2),hw,hv]
  exact ⟨by norm_num,fun v hv => scaled_diff (scaled_safe hσ (by norm_num) (hh v hv)),
    fun v hv => scaled_value (scaled_safe hσ (by norm_num) (hh v hv))⟩

theorem near_dual_diff {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) :
    DifferentiableAt ℂ (mainDual σ) w ∧ ‖deriv (mainDual σ) w‖ ≤ 2.5e-6 := by
  have hr : |w.re| < 4 := by linarith [near_re hw]
  have hu := (dual_analytic (.inl hr)).differentiableAt.hasDerivAt
  have hq := near_Q hσ hw
  have hd := (hq.diff w (by norm_num)).hasDerivAt
  rw [dual_split]
  have hh := (hu.add hd).add (quad_diff σ w)
  refine ⟨hh.differentiableAt,?_⟩
  have hl : ‖deriv dualU w‖ ≤ 1.12e-6 := by
    rw [dual_derivative (.inl hr),norm_neg]
    exact Kernel.U_tube (by rw [dual_re,abs_neg]; linarith [near_re hw])
  have ht : ‖I*β+2*γ*dual w‖ ≤ 5.1e-10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,Complex.norm_of_nonneg (by norm_num [β] : 0 ≤ β),
      norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg γ_pos.le,dual_size]
    unfold β γ
    linarith only [hw]
  rw [hh.deriv]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) ht).trans ?_)
  linarith only [hl,hq.first]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.near_dual_diff
