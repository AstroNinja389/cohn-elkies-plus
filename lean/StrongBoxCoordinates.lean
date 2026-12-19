import StrongBoxGeometry

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Rectangle

theorem point_sq (s y : ℝ) : Complex.normSq (point s y) = d s y := by
  rw [Complex.normSq_apply,point,Path.xy_re,Path.xy_im,d]
  ring

theorem point_denom (s y : ℝ) : denominator (k*point s y) = C s+v y := by
  rw [denom_eq,Complex.re_ofReal_mul,Complex.im_ofReal_mul,point,Path.xy_re,Path.xy_im,
    mul_neg,mul_neg,cos_neg]
  unfold C v K k
  ring_nf

theorem real_point {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    (Z (point s y)).re = (2*s*S s-(d s y-2*y)*u y)/(d s y*(C s+v y)) := by
  rw [real_Z (point_strip hy s) (point_ne hs y),point_sq,point_denom,
    point,Path.xy_re,Path.xy_im,mul_neg k,mul_neg (2:ℝ) (k*y),sin_neg]
  unfold S u K k
  ring_nf

theorem imag_point {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    -(Z (point s y)).im = (2*s*u y+(d s y-2*y)*S s)/(d s y*(C s+v y)) := by
  obtain ⟨hr,hi⟩ := tanh_parts (kw_im (point_strip hy s))
  have hd := denom_pos (kw_im (point_strip hy s))
  rw [point_denom] at hd
  have hp := d_pos hs y
  rw [Z_explicit (point_ne hs y),Complex.mul_im,hr,hi,point_denom,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im,point_sq,
    point,Path.xy_re,Path.xy_im,mul_neg k,mul_neg (2:ℝ) (k*y),sin_neg]
  norm_num
  rw [show 2*(k*s) = K*s by unfold k K; ring,show 2*(k*y) = K*y by unfold k K; ring]
  unfold S u
  field_simp
  ring

theorem circle (y : ℝ) : u y^2+v y^2 = 1 := sin_sq_add_cos_sq _

theorem hyperbola (s : ℝ) : C s^2-S s^2 = 1 := cosh_sq_sub_sinh_sq _

theorem trig_sq (s y : ℝ) : (C s-v y)*(C s+v y) = S s^2+u y^2 := by
  linarith only [circle y,hyperbola s]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.real_point
#print axioms Quantitative.Rectangle.imag_point
