import StrongLambertSeries

noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem log_ratio {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    2*log (1-x)-log (1-x^2) ≤ -2*x := by
  have hp : 0 < 1-x := by linarith
  have hh := Angle.log_lower_at (show 1 ≤ (1+x)/(1-x) from
    (le_div_iff₀ hp).mpr (by linarith))
  have he : ((1+x)/(1-x)-1)/((1+x)/(1-x)+1) = x := by field_simp; ring
  rw [he,log_div (by positivity) hp.ne'] at hh
  rw [show 1-x^2 = (1+x)*(1-x) by ring,log_mul (by positivity) hp.ne']
  linarith only [hh,pow_nonneg hx 3,pow_nonneg hx 5]

theorem U_range {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    2*U x-U (x^2) ≤ -2*x-2*x^2 := by
  let f (i : ℕ) := 2*uTerm x i-uTerm (x^2) i
  have he : Summable f := ((U_sum hx hu).mul_left 2).sub (U_sum (sq_nonneg x) (by nlinarith))
  have hh (i : ℕ) : f i ≤ -2*x^(i+1) := by
    unfold f uTerm
    rw [pow_right_comm x 2]
    exact log_ratio (by positivity) ((power_le hx hu i).trans_lt hu)
  have ht : (∑' j, f (j+2)) ≤ 0 := tsum_nonpos fun j =>
    (hh _).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hw : 2*U x-U (x^2) = ∑' i, f i := by
    unfold U f
    rw [Summable.tsum_sub ((U_sum hx hu).mul_left 2)
      (U_sum (sq_nonneg x) (by nlinarith)),tsum_mul_left]
  rw [hw,← he.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one]
  have h₀ := hh 0
  have h₁ := hh 1
  norm_num at h₀ h₁
  linarith only [ht,h₀,h₁]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.U_range
