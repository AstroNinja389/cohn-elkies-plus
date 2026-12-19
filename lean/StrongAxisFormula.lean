import StrongAxisAnalytic

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def z (y : ℝ) := (fullZ (axis y)).re
def dz (y : ℝ) := (deriv fullZ (axis y)).im

theorem z_diff {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : HasDerivAt z (dz y) y :=
  axis_diff (full_diff (axis_wall hy)).1.hasDerivAt

theorem z_cont : ContinuousOn z (Icc 0 2) :=
  fun _ hy => (z_diff hy).continuousAt.continuousWithinAt

theorem dz_cont : ContinuousOn dz (Icc 0 2) := by
  intro y hy
  exact (Complex.continuous_im.continuousAt.comp
    ((full_analytic (axis_wall hy)).1.deriv.continuousAt.comp
      axis_cont.continuousAt)).continuousWithinAt

theorem z_pos {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : 0 < z y := (full_diff (axis_wall hy)).2.2

theorem z_zero : z 0 = π/2 := by rw [z,(upper_eq (axis_strip (by norm_num : |(0:ℝ)| < 2))).1]; exact axisZ_zero

theorem z_two : z 2 = 2/π := by
  have he : fullZ (axis 0) = ↑(π/2:ℝ) := by
    rw [(upper_eq (axis_strip (by norm_num : |(0:ℝ)| < 2))).1]
    simp [axis,Z,k,B,F]; ring
  have hh := (full_dual (axis_wall (y := 0) (by norm_num))).1
  rw [dual_axis,sub_zero,he,← Complex.ofReal_inv,inv_div] at hh
  rw [z,hh,Complex.ofReal_re]

theorem axis_tan {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) : fullZ (axis y) = ↑((2-y)/y*tan (k*y):ℝ) := by
  have hh : axis y ≠ 0 := norm_pos_iff.mp (by rw [axis_norm hy.1.le]; exact hy.1)
  have he : (k:ℂ)*axis y = -(↑(k*y)*I) := by unfold axis; push_cast; ring
  have hs := axis_strip (show |y| < 2 by rw [abs_of_pos hy.1]; exact hy.2)
  have hi : (2:ℂ)/axis y-I = ↑((2-y)/y:ℝ)*I := by
    have hn : (↑y:ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
    unfold axis
    push_cast
    field_simp
    linear_combination -2*Complex.I_sq
  have hu : fullZ (axis y) = ↑((2-y)/y*tan (k*y):ℝ) := by
    rw [(upper_eq hs).1,Z_explicit hh,hi,he,Complex.tanh_neg,Complex.tanh_mul_I,← Complex.ofReal_tan,
      Complex.ofReal_mul ((2-y)/y)]
    linear_combination -(↑((2-y)/y:ℝ)*↑(tan (k*y)))*Complex.I_sq
  exact hu

theorem z_tan {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) : z y = (2-y)/y*tan (k*y) := by
  rw [z,axis_tan hy,Complex.ofReal_re]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.z_tan
#print axioms Quantitative.Saddle.z_two
