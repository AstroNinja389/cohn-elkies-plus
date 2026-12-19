import StrongKernelAxis
import StrongCauchyPair

noncomputable section
open Real Set Quantitative.Central
open scoped ComplexConjugate
namespace Quantitative.Saddle

def dualU := Kernel.U ∘ dual

theorem dual_line (y s : ℝ) : dual (line y s) = line (2-y) (-s) := by
  simp [line_eq,dual,axis]
  ring

theorem dual_analytic {w : ℂ} (hw : |w.re| < 4 ∨ w ∈ wall) : AnalyticAt ℂ dualU w := by
  have hh : AnalyticAt ℂ dual w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Filter.Eventually.of_forall fun v => (dual_deriv v).differentiableAt
  have hu : |(dual w).re| < 4 ∨ dual w ∈ wall :=
    hw.imp (by rw [dual_re,abs_neg]; exact id) dual_wall
  exact (Kernel.U_analytic hu).comp hh

theorem dual_vertical : Vertical dualU := by
  refine ⟨fun _ hw => dual_analytic (.inr hw),?_⟩
  intro y _
  rw [dualU,Function.comp_apply,dual_axis]
  have he (t : ℝ) : -conj (axis t) = axis t := by simp [axis]
  have hh := Kernel.U_reflect (axis (2-y))
  rw [he] at hh
  have ht := congrArg Complex.im hh
  rw [Complex.conj_im] at ht
  linarith

theorem dual_derivative {w : ℂ} (hw : |w.re| < 4 ∨ w ∈ wall) :
    deriv dualU w = -deriv Kernel.U (dual w) := by
  have hu : |(dual w).re| < 4 ∨ dual w ∈ wall :=
    hw.imp (by rw [dual_re,abs_neg]; exact id) dual_wall
  simpa only [dualU,mul_neg_one] using
    (((Kernel.U_analytic hu).differentiableAt.hasDerivAt).comp w (dual_deriv w)).deriv

theorem dual_slope (y : ℝ) : ‖deriv dualU (axis y)‖ ≤ 1.04e-7 := by
  rw [dual_derivative (.inl (by simp [axis])),norm_neg]
  exact Kernel.U_axis (by simp [axis])

theorem dual_second {w : ℂ} (hw : |w.re| ≤ 1) :
    ‖deriv (deriv dualU) w‖ ≤ 2.24e-6 := by
  have hx (v : ℂ) (hv : ‖v-w‖ ≤ 0.5) : |v.re| ≤ 1.5 := by
    have hh := (Complex.abs_re_le_norm _).trans hv
    rw [Complex.sub_re] at hh
    linarith [abs_sub_abs_le_abs_sub v.re w.re]
  have hd : DiskEstimate (deriv dualU) w 0.5 1.12e-6 := by
    refine ⟨by norm_num,fun v hv => (dual_analytic (.inl
      (show |v.re| < 4 by linarith [hx v hv]))).deriv.differentiableAt,?_⟩
    intro v hv
    rw [dual_derivative (.inl (by linarith [hx v hv] : |v.re| < 4)),norm_neg]
    exact Kernel.U_tube (by rw [dual_re,abs_neg]; exact hx v hv)
  exact hd.first.trans (by norm_num)

theorem dual_change {s y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (hs : |s| ≤ 1) :
    |(dualU (line y s)).re-(dualU (axis y)).re| ≤ 2.24e-6*s^2 := by
  apply variation dual_vertical hy (by norm_num)
  intro t ht
  apply dual_second
  simpa [line_eq,axis] using ht.trans hs

end Quantitative.Saddle
#print axioms Quantitative.Saddle.dual_change
#print axioms Quantitative.Saddle.dual_slope
