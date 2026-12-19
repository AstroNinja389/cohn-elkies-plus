import StrongZSign
import StrongROrder

noncomputable section
open Real Set Filter Topology Quantitative.Central
open scoped ComplexConjugate
open Complex (I)
namespace Quantitative.Saddle

theorem line_strip {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) : line y s ∈ strip := by
  change |(line y s).im| < 2
  simpa only [line_eq,Complex.add_im,Complex.ofReal_im,zero_add,axis_im,
    abs_neg,abs_of_pos hy.1] using hy.2

theorem line_mirror (y s : ℝ) : line y (-s) = -conj (line y s) := by
  simp [line_eq,axis]; ring

theorem Z_mirror {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    Z (line y (-s)) = conj (Z (line y s)) := by
  have hn (t : ℝ) : line y t ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp [line_eq,axis_im] at hh
    linarith [hy.1]
  rw [Z_explicit (hn _),Z_explicit (hn _),line_mirror,
    mul_neg,Complex.tanh_neg,div_neg]
  simp only [map_mul,map_sub,map_div₀,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
    Complex.tanh_eq_sinh_div_cosh,← Complex.sinh_conj,← Complex.cosh_conj]
  ring

theorem r_mirror {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    r (line y (-s)) = conj (r (line y s)) := by
  apply mul_right_cancel₀ (Z_ne (line_strip hy (-s)))
  rw [rZ (line_strip hy _),Z_mirror hy,← map_mul,rZ (line_strip hy _),line_mirror]
  simp only [map_sub,map_one,map_div₀,map_ofNat,map_mul,Complex.conj_I]; ring

theorem dZ_mirror {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    -deriv Z (line y (-s)) = conj (deriv Z (line y s)) := by
  have hh := (line_deriv (Z_diff (line_strip hy (-s)))).scomp s (hasDerivAt_id' s).neg
  have hk := real_conj_deriv (line_deriv (Z_diff (line_strip hy s)))
  simp only [Function.comp_def,neg_smul,one_smul,Z_mirror hy] at hh
  exact hh.unique hk

theorem H_mirror {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    (H (line y (-s))).re = (H (line y s)).re := by
  let f (t : ℝ) := H (line y (-t))-conj (H (line y t))
  have hd (t : ℝ) : HasDerivAt (fun u => H (line y u))
      (r (line y t)*deriv Z (line y t)) t := by
    rw [← (H_deriv (line_strip hy t)).deriv]
    exact line_deriv (H_deriv (line_strip hy t)).differentiableAt
  have he (t : ℝ) : HasDerivAt f 0 t := by
    have hh := (hd (-t)).scomp t (hasDerivAt_id' t).neg
    have hk := real_conj_deriv (hd t)
    have hl := hh.sub hk
    simp only [Function.comp_def,neg_smul,one_smul,r_mirror hy,map_mul,← dZ_mirror hy,
      mul_neg,sub_self] at hl
    exact hl
  have hh := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) s 0
  simpa [f,sub_eq_zero] using congrArg Complex.re hh

end Quantitative.Saddle
#print axioms Quantitative.Saddle.H_mirror
