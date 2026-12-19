import StrongMainDual

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def vSlope (σ y : ℝ) := (deriv (mainDual σ) (axis y)).im
def coeff (σ y : ℝ) := axisR y + vSlope σ y/dz y

variable {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Icc (0:ℝ) 2)
include hσ hy

theorem vSpeed : |vSlope σ y| ≤ 7e-7 ∧ (y ≤ 1 → |vSlope σ y| ≤ 1.06e-7) := by
  have hh := abs_le.mp ((Complex.abs_im_le_norm _).trans (dual_slope y))
  have hl : |β-2*γ*(2-y)| ≤ 5e-10 := by
    unfold β γ
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  rw [vSlope,dual_speed hσ hy]
  constructor
  · have ht := abs_le.mp ((Complex.abs_im_le_norm _).trans (scaled_slope hσ hy))
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2,(abs_le.mp hl).1,(abs_le.mp hl).2]
  intro hu
  have ht := abs_le.mp ((Complex.abs_im_le_norm _).trans (scaled_short_slope hσ hu))
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2,(abs_le.mp hl).1,(abs_le.mp hl).2]

theorem coeff_change :
    |coeff σ y-axisR y| ≤ 5e-6 ∧ (y ≤ 1 → |coeff σ y-axisR y| ≤ 7.1e-7) := by
  have hh : 0.15 ≤ |dz y| := by linarith [dz_bound hy,neg_le_abs (dz y)]
  rw [coeff,add_sub_cancel_left,abs_div]
  have hp : 0 < |dz y| := by linarith
  constructor
  · rw [div_le_iff₀ hp]; linarith only [hh,(vSpeed hσ hy).1]
  intro hu
  rw [div_le_iff₀ hp]
  linarith only [hh,(vSpeed hσ hy).2 hu]

theorem main_station :
    (deriv (fullH+mainDual σ) (axis y)).im = coeff σ y*dz y := by
  have hn : dz y ≠ 0 := ne_of_lt ((dz_bound hy).trans_lt (by norm_num))
  rw [((verticalH.analytic _ (axis_wall hy)).differentiableAt.hasDerivAt.add
    ((main_vertical hσ).analytic _ (axis_wall hy)).differentiableAt.hasDerivAt).deriv,
    Complex.add_im,H_deriv_im hy,coeff,add_mul,div_mul_cancel₀ _ hn]
  rfl

omit hy in
theorem coeff_cont : ContinuousOn (coeff σ) (Icc 0 2) := by
  have hc : ContinuousOn (vSlope σ) (Icc 0 2) := by
    intro x hx
    exact (Complex.continuous_im.continuousAt.comp
      (((main_vertical hσ).analytic _ (axis_wall hx)).deriv.continuousAt.comp
        axis_cont.continuousAt)).continuousWithinAt
  exact axisR_cont.add (hc.div dz_cont (fun _ hx =>
    ne_of_lt ((dz_bound hx).trans_lt (by norm_num))))

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_station
#print axioms Quantitative.Saddle.coeff_change
#print axioms Quantitative.Saddle.coeff_cont
