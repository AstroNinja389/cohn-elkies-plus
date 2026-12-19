import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A quadratic majorant for the sine needed for the explicit
holomorphic comparison in §7. -/
noncomputable section
open Real
namespace Quantitative.Rectangle

theorem cosine_parabola {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    cos (π/2*x) ≤ 1-x^2 := by
  have hh : x*(√2/2) ≤ sin (π/4*x) := by
    simpa [mul_comm x,sin_pi_div_four] using
      strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
        ⟨show (0:ℝ) ≤ π/4 by positivity,show π/4 ≤ π by linarith [pi_pos]⟩
        (sub_nonneg.mpr hu) hx
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,div_pow,sq_sqrt (by norm_num)] at ht
  rw [show π/2*x = 2*(π/4*x) by ring,cos_two_mul]
  linarith only [ht,sin_sq_add_cos_sq (π/4*x)]

theorem sine_parabola {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    sin (π*t) ≤ 4*t*(1-t) := by
  have hh := cosine_parabola (abs_nonneg (1-2*t)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [sq_abs,← abs_of_nonneg (show 0 ≤ π/2 by positivity),← abs_mul,cos_abs,
    show π/2*(1-2*t) = π/2 - π*t by ring,cos_pi_div_two_sub] at hh
  linarith

theorem edge_sine {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    (2*y)^2 ≤ 0.637*(6.283*y/2)-sin (6.283*y)/4 := by
  let t := 6.283*y/π
  have ht : 0 ≤ t := by unfold t; positivity
  have hl : 1.9998*y ≤ t := by
    unfold t
    rw [le_div_iff₀ pi_pos]
    linarith only [hy,mul_le_mul_of_nonneg_left pi_lt_d6.le hy]
  have hh : t ≤ 2*y := by
    unfold t
    rw [div_le_iff₀ pi_pos]
    linarith only [hy,mul_le_mul_of_nonneg_left pi_gt_d6.le hy]
  have hs := sine_parabola ht (by linarith)
  rw [show π*t = 6.283*y by unfold t; field_simp] at hs
  linarith only [hs,hh,hy,mul_le_mul_of_nonneg_left hu hy,
    pow_le_pow_left₀ (by positivity) hl 2]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.sine_parabola
#print axioms Quantitative.Rectangle.edge_sine
