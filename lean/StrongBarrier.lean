import StrongArgument
import StrongParabola

/-! A logarithmic comparison function on the half-strip. Its angular
frequency is strictly below 2π so the logarithm is regular even at
the upper corner. -/
noncomputable section
open Real
namespace Quantitative.Rectangle

def polar (q y : ℝ) : ℂ := q * Complex.exp (↑(6.283*y)*Complex.I)
def barrier (v m q y : ℝ) :=
  0.637*(v+m)*Complex.arg (1+polar q y)-v/4*(q*sin (6.283*y))

variable {q y v m b : ℝ}

theorem theta_lt (hu : y ≤ 1/2) : 6.283*y < π := by linarith [pi_gt_d6]

theorem polar_norm (hq : 0 ≤ q) (y : ℝ) : ‖polar q y‖ = q := by
  rw [polar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,
    Complex.norm_exp_ofReal_mul_I,mul_one]

theorem polar_im (q y : ℝ) : (1+polar q y).im = q*sin (6.283*y) := by
  rw [Complex.add_im,Complex.one_im,zero_add,polar,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

theorem polar_real (hq : 0 ≤ q) (hu : q ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    0 < (1+polar q y).re := by
  have hc : 0 < cos (6.283*y/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [theta_lt hy']⟩
  have hh : -1 < cos (6.283*y) := by
    have ht := cos_two_mul (6.283*y/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
    nlinarith
  rw [Complex.add_re,Complex.one_re,polar,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  rcases hq.eq_or_lt with he | hp
  · rw [← he]; norm_num
  · linarith only [hu,mul_lt_mul_of_pos_left hh hp]

theorem barrier_edge (hv : 0 ≤ v) (hm : 0 ≤ m) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    v*(2*y)^2+m*(2*y) ≤ barrier v m 1 y := by
  unfold barrier polar
  rw [Complex.ofReal_one,one_mul,arg_unit (by positivity) (theta_lt hu)]
  linarith only [mul_le_mul_of_nonneg_left (edge_sine hy hu) hv,mul_nonneg hm hy]

theorem barrier_pos (hv : 0 ≤ v) (hm : 0 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hy : 0 ≤ y) (hu : y ≤ 1/2) : 0 ≤ barrier v m q y := by
  have hi := mul_nonneg hq (sin_nonneg_of_nonneg_of_le_pi
    (by positivity : 0 ≤ 6.283*y) (theta_lt hu).le)
  have hn : ‖1+polar q y‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,polar_norm hq]
    linarith
  have ha := arg_lower (by rwa [polar_im]) hn
  rw [polar_im] at ha
  unfold barrier
  linarith only [mul_le_mul_of_nonneg_left ha (add_nonneg hv hm),
    mul_nonneg hv hi,mul_nonneg hm hi]

theorem barrier_bound (hv : 0 ≤ v) (hm : 0 ≤ m) (hq : 0 ≤ q) (hb : q ≤ b) (hb' : b < 1)
    (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    barrier v m q y ≤ 6.283*b*(0.637*(v+m)/(1-b)-v/4)*y := by
  have h₀ : 0 < 1-b := by linarith
  have hi := mul_nonneg hq (sin_nonneg_of_nonneg_of_le_pi
    (by positivity : 0 ≤ 6.283*y) (theta_lt hu).le)
  have hr : 1-b ≤ (1+polar q y).re := by
    have hh := Complex.abs_re_le_norm (polar q y)
    rw [polar_norm hq] at hh
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp hh).1]
  have ha := arg_upper (by rwa [polar_im]) (h₀.trans_le hr)
  rw [polar_im] at ha
  have ht := ha.trans (div_le_div_of_nonneg_left hi h₀ hr)
  have hn : 0 ≤ 0.637*(v+m)/(1-b)-v/4 := by
    rw [sub_nonneg,le_div_iff₀ h₀]
    nlinarith
  have he : q*sin (6.283*y) ≤ 6.283*b*y := by
    linarith only [mul_le_mul_of_nonneg_left (sin_le (show 0 ≤ 6.283*y by positivity)) hq,
      mul_le_mul_of_nonneg_right hb hy]
  refine le_trans ?_ (show (0.637*(v+m)/(1-b)-v/4)*(q*sin (6.283*y)) ≤ _ by
    linarith only [mul_le_mul_of_nonneg_left he hn])
  unfold barrier
  refine (sub_le_sub (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 0.637*(v+m))) le_rfl).trans_eq ?_
  ring

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.barrier_edge
#print axioms Quantitative.Rectangle.barrier_pos
#print axioms Quantitative.Rectangle.barrier_bound
