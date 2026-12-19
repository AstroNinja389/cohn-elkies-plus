import StrongZSpeed
import StrongLineSymmetry

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem top_Z (s : ℝ) : fullZ (line 0 s) = curve s := by
  rw [line_eq,show axis 0 = 0 by simp [axis],add_zero,(upper_eq (real_strip s)).1,Z_line]

theorem top_im (s : ℝ) : -(fullZ (line 0 s)).im = tanh (k*s) := by
  rw [top_Z,k,show π/4*s = π*s/4 by ring]
  by_cases hn : s = 0
  · simp [hn,curve,Complex.div_ofNat_im]
  rw [curve,ite_eq_right hn,Complex.sub_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re]
  ring

theorem line_minus_im {y s : ℝ} (hy : y ∈ Icc (0:ℝ) 2) :
    HasDerivAt (fun t => -(fullZ (line y t)).im) (-(deriv fullZ (line y s)).im) s := by
  simpa only [Complex.I_mul_re] using
    line_re (((full_diff (line_wall hy s)).1.hasDerivAt).const_mul I)

theorem top_deriv (s : ℝ) : (deriv fullZ (line 0 s)).im ≤ 0 := by
  have hh := line_minus_im (s := s) (y := 0) (by norm_num)
  simp_rw [top_im] at hh
  have hd := (hasDerivAt_sinh (k*s)).fun_div (hasDerivAt_cosh (k*s)) (Real.cosh_pos _).ne'
  simp only [← Real.tanh_eq_sinh_div_cosh,← pow_two,Real.cosh_sq_sub_sinh_sq] at hd
  have ht := hd.comp s ((hasDerivAt_id' s).const_mul k)
  apply neg_nonneg.mp
  rw [hh.unique ht]
  have := k_pos
  positivity

theorem bottom_im {s : ℝ} (hn : s ≠ 0) :
    -(fullZ (line 2 s)).im = s^2/(s^2+4)*(cosh (k*s)/sinh (k*s)) := by
  have he : line 2 s = dual (line 0 (-s)) := by
    simp [line_eq,axis,dual]; ring
  have hl : sinh (k*s) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero k_pos.ne' hn)
  have hc := (Real.cosh_pos (k*s)).ne'
  rw [he,(full_dual (line_wall (by norm_num) _)).1,top_Z,curve_reflect,Complex.inv_im,
    Complex.normSq_apply,Complex.conj_re,Complex.conj_im,curve,ite_eq_right hn,
    show π*s/4 = k*s by unfold k; ring,Real.tanh_eq_sinh_div_cosh]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_mul_re,
    Complex.I_mul_im,neg_zero,sub_zero,zero_sub,neg_neg]
  field_simp
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.top_deriv
#print axioms Quantitative.Saddle.bottom_im
