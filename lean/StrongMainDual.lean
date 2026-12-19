import StrongDualFar
import StrongScaledBounds

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def quad (σ : ℝ) (w : ℂ) :=
  -(dualU (axis 2)+scaledQ σ (axis 2))-I*β*dual w-γ*(dual w)^2

def mainDual (σ : ℝ) := mainP Kernel.U σ ∘ dual

theorem dual_split (σ : ℝ) : mainDual σ = dualU+scaledQ σ+quad σ := by
  funext w
  simp only [mainDual,Function.comp_apply,mainP,perturbed,Pi.add_apply,quad,dualU,
    scaledQ,argQ,dual_axis,sub_self,show axis 0 = 0 by simp [axis],
    show offset σ 0 = -I*σ by simp [offset]]
  ring

theorem quad_diff (σ : ℝ) (w : ℂ) :
    HasDerivAt (quad σ) (I*β+2*γ*dual w) w := by
  have hd := dual_deriv w
  have he := ((hd.const_mul (I*β)).const_sub (-(dualU (axis 2)+scaledQ σ (axis 2)))).fun_sub
    ((hd.fun_pow 2).const_mul (γ:ℂ))
  convert he using 1
  · rfl
  norm_num
  ring

theorem quad_vertical {σ : ℝ} (hσ : 0 < σ) : Vertical (quad σ) := by
  constructor
  · intro w _
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Filter.Eventually.of_forall fun v => (quad_diff σ v).differentiableAt
  intro y _
  rw [quad,Complex.sub_im,Complex.sub_im,Complex.neg_im,Complex.add_im,
    dual_vertical.real 2 (by norm_num),(scaled_vertical hσ).real 2 (by norm_num),dual_axis]
  simp [axis,sq,Complex.mul_re,Complex.mul_im]

theorem main_vertical {σ : ℝ} (hσ : 0 < σ) : Vertical (mainDual σ) := by
  rw [dual_split]
  exact (dual_vertical.add (scaled_vertical hσ)).add (quad_vertical hσ)

theorem quad_change (σ y s : ℝ) :
    (quad σ (line y s)).re-(quad σ (axis y)).re = -γ*s^2 := by
  rw [quad,quad,dual_line,dual_axis]
  simp only [Complex.sub_re,line_eq]
  simp [axis,sq,Complex.mul_re,Complex.mul_im]
  ring

theorem dual_speed {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Icc (0:ℝ) 2) :
    (deriv (mainDual σ) (axis y)).im = (deriv dualU (axis y)).im +
      (deriv (scaledQ σ) (axis y)).im + (β-2*γ*(2-y)) := by
  have hu := (dual_vertical.analytic _ (axis_wall hy)).differentiableAt.hasDerivAt
  have hq := ((scaled_vertical hσ).analytic _ (axis_wall hy)).differentiableAt.hasDerivAt
  rw [dual_split,((hu.add hq).add (quad_diff σ (axis y))).deriv,
    Complex.add_im,Complex.add_im,Complex.add_im,dual_axis]
  simp [axis,Complex.mul_re,Complex.mul_im]
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_vertical
#print axioms Quantitative.Saddle.dual_speed
#print axioms Quantitative.Saddle.quad_change
