import StrongZSign
import StrongROrder

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

def basePhase (y s : ℝ) := (horizontal fullH (axisR y) y s).re

def baseSlope (y s : ℝ) :=
  ((r (line y s) - (axisR y:ℂ))*deriv fullZ (line y s)).re

theorem base_deriv {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    HasDerivAt (basePhase y) (baseSlope y s) s := by
  have hs : line y s ∈ strip := by
    change |(line y s).im| < 2
    simpa only [line_eq,Complex.add_im,Complex.ofReal_im,zero_add,axis_im,
      abs_neg,abs_of_pos hy.1] using hy.2
  have ht := strip_domain.isOpen.eventually_mem hs
  have hz : fullZ =ᶠ[𝓝 (line y s)] Z := ht.mono fun _ hx => (upper_eq hx).1
  have hh : fullH =ᶠ[𝓝 (line y s)] H := ht.mono fun _ hx => (upper_eq hx).2
  have he := ((H_deriv hs).congr_of_eventuallyEq hh).fun_sub
    (((Z_diff hs).hasDerivAt.congr_of_eventuallyEq hz).const_mul (axisR y:ℂ))
  rw [← sub_mul,← hz.deriv_eq] at he
  exact line_re he

theorem slope_part {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) :
    baseSlope y s ≤ -((-(r (line y s)).im)*(-(deriv fullZ (line y s)).im)) := by
  rw [baseSlope,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero,neg_mul_neg]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (r_order hy s)) (real_speed hy hs)]

theorem slope_nonpos {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) : baseSlope y s ≤ 0 :=
  (slope_part hy hs).trans (neg_nonpos.mpr (mul_nonneg (neg_nonneg.mpr (r_im_nonpos hy hs))
    (neg_nonneg.mpr (imag_nonpos (line_wall (Ioo_subset_Icc_self hy) s)))))

theorem slope_bound {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) (hu : s < 1) :
    baseSlope y s ≤ -0.016*y*s := by
  have hh := mul_le_mul (r_im_gap hy hs hu.le) (imag_speed hy hs hu)
    (by norm_num) (neg_nonneg.mpr (r_im_nonpos hy hs))
  linarith only [slope_part hy hs,hh,mul_nonneg hy.1.le hs]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.base_deriv
#print axioms Quantitative.Saddle.slope_bound
