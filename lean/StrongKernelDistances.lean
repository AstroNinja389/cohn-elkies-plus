import StrongStripKernel

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem exp_floor {x : ℝ} (hx : 0 ≤ x) :
    1+x+x^2/2+x^3/6+x^4/24+x^5/120 ≤ exp x := by
  have hh := sum_le_exp_of_nonneg hx 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  linarith

theorem cosh_floor {x c r : ℝ} (hx : c ≤ |x|) (hc : 0 ≤ c) (hr : 1 ≤ r)
    (hu : r ≤ 1+c+c^2/2+c^3/6+c^4/24+c^5/120) :
    (r+r⁻¹)/2 ≤ cosh x := by
  have hp : 0 < r := by linarith
  rw [← cosh_log hp,cosh_le_cosh,abs_of_nonneg (log_nonneg hr)]
  exact ((log_le_iff_le_exp hp).mpr (hu.trans (exp_floor hc))).trans hx

theorem gap_at {z : ℂ} {c r : ℝ} (hx : c ≤ |κ*z.re|) (hc : 0 ≤ c) (hr : 1 ≤ r)
    (hu : r ≤ 1+c+c^2/2+c^3/6+c^4/24+c^5/120) :
    (r+r⁻¹)/2-1 ≤ gap z :=
  sub_le_sub (cosh_floor hx hc hr hu) (cos_le_one _)

theorem dist_scale {z : ℂ} {d : ℝ} (hx : d ≤ |z.re|) (hd : 0 ≤ d) :
    1.570796*d ≤ |κ*z.re| := by
  rw [abs_mul,abs_of_pos κ_pos]
  exact mul_le_mul (by unfold κ; linarith [pi_gt_d6]) hx hd κ_pos.le

theorem left_gap {z : ℂ} (h : 0.345 ≤ |z.re|) : 0.15 ≤ gap z := by
  have hh := gap_at (z := z) (r := 1.719) (c := 0.5419)
    (by linarith [dist_scale h (by norm_num)]) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) hh

theorem right_gap {z : ℂ} (h : 0.645 ≤ |z.re|) : 0.55 ≤ gap z := by
  have hh := gap_at (z := z) (r := 2.75) (c := 1.013)
    (by linarith [dist_scale h (by norm_num)]) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) hh

theorem reflected_gap {z : ℂ} (h : 8 ≤ |z.re|) : 1600 ≤ gap z := by
  have hh := gap_at (z := z) (r := 3300) (c := 12)
    (by linarith [dist_scale h (by norm_num)]) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) hh

theorem k_upper {z : ℂ} (h : admissible z) (hy : z.im ≤ 0) :
    (k z).re ≤ 1.571*(-z.im)/(4*gap z) := by
  rw [k_re h]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num) (gap_pos h)).le
  rw [← sin_neg,← mul_neg]
  exact (sin_le (mul_nonneg κ_pos.le (neg_nonneg.mpr hy))).trans
    (mul_le_mul_of_nonneg_right (by unfold κ; linarith [pi_lt_d6]) (neg_nonneg.mpr hy))

theorem k_slope {z : ℂ} {x r : ℝ} (h : admissible z) (hy : z.im ≤ 0)
    (hg : x ≤ gap z) (hr : 0 ≤ r) (hh : 1.571 ≤ 4*x*r) :
    (k z).re ≤ r*(-z.im) := by
  refine (k_upper h hy).trans ?_
  rw [div_le_iff₀ (mul_pos (by norm_num) (gap_pos h))]
  have hh' : 1.571 ≤ 4*gap z*r := hh.trans (by gcongr)
  linarith only [mul_le_mul_of_nonneg_right hh' (neg_nonneg.mpr hy)]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.left_gap
#print axioms Quantitative.Central.Kernel.k_slope
