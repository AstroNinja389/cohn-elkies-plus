import StrongBoxCoordinates

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Rectangle

theorem point_sinh (s y : ℝ) :
    (Complex.sinh (2*(k*point s y))).re = S s*v y ∧
    (Complex.sinh (2*(k*point s y))).im = -(C s*u y) := by
  rw [Complex.sinh,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_re,
    Complex.sub_im,Complex.exp_re,Complex.exp_re,Complex.exp_im,Complex.exp_im,
    Complex.neg_re,Complex.neg_im,two_mul,Complex.add_re,Complex.add_im,← two_mul,← two_mul,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,point,Path.xy_re,Path.xy_im,
    show 2*(k*s) = K*s by unfold k K; ring,show 2*(k*(-y)) = -(K*y) by unfold k K; ring,
    neg_neg,cos_neg,sin_neg]
  unfold S C u v
  rw [sinh_eq,cosh_eq]
  constructor <;> ring

theorem point_sinh_sq (s y : ℝ) :
    Complex.normSq (Complex.sinh (2*(k*point s y))) = S s^2+u y^2 := by
  rw [Complex.normSq_apply,(point_sinh s y).1,(point_sinh s y).2]
  linear_combination S s^2*(circle y)+u y^2*(hyperbola s)

def Hslope (s y : ℝ) :=
  K*((1-y/2)*C s*u y-s/2*S s*v y)/(S s^2+u y^2)-y/d s y

theorem depth_slope {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    (deriv H (point s y)).im = Hslope s y := by
  rw [H_formula (point_strip hy s) (point_ne hs y),Complex.sub_im,Complex.div_im,
    Complex.div_im,(point_sinh s y).1,(point_sinh s y).2,point_sinh_sq,point_sq,
    mul_assoc (2:ℂ),two_mul,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    h,Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.I_mul_re,Complex.I_mul_im,point,Path.xy_re,Path.xy_im,
    Complex.one_re,Complex.one_im]
  unfold Hslope k K
  ring

theorem depth_H {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    HasDerivAt (fun x => (H (point s x)).re) (Hslope s y) y := by
  have hh : HasDerivAt (fun z : ℂ => ↑s+ -I*z) (-I) (↑y) := by
    simpa using ((hasDerivAt_id' (↑y:ℂ)).const_mul (-I)).const_add (s:ℂ)
  have he (x : ℝ) : (↑s:ℂ)+ -I*x = point s x := by simp [point,Path.xy,mul_comm]
  have hw := (H_deriv (point_strip hy s)).differentiableAt.hasDerivAt
  rw [← he y] at hw
  have ht := (hw.comp (↑y:ℂ) hh).real_of_complex
  simpa only [Function.comp_apply,he,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg,
    depth_slope hs hy] using ht

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.depth_H
