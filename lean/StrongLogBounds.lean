import StrongTangent
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Real
namespace Quantitative.Angle

theorem log_lower_at {x : ℝ} (hx : 1 ≤ x) :
    2*((x-1)/(x+1) + ((x-1)/(x+1))^3/3 + ((x-1)/(x+1))^5/5) ≤ log x := by
  have ha := sub_nonneg.mpr hx
  have hs := Real.hasSum_log_one_add ha
  have hh := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [hs.tsum_eq,add_sub_cancel,show x-1+2=x+1 by ring] at hh
  norm_num [Finset.sum_range_succ] at hh
  linarith

theorem L_ge {x a : ℝ} (hx : 0 < x) (ha : 1 ≤ a)
    (h : a*3.141593 ≤ 2*2.7182818283*x) :
    2*((a-1)/(a+1) + ((a-1)/(a+1))^3/3 + ((a-1)/(a+1))^5/5)/2 ≤ L x := by
  unfold L
  rw [← log_mul (by positivity) hx.ne',div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((log_lower_at ha).trans
    (log_le_log (by linarith : 0 < a) ?_)) (by norm_num)
  rw [le_div_iff₀ pi_pos]
  linarith only [mul_le_mul_of_nonneg_left pi_lt_d6.le (by linarith : 0 ≤ a),
    mul_le_mul_of_nonneg_right exp_one_gt_d9.le hx.le,h]

theorem L61 : 0.027 ≤ L 0.61 := by
  refine le_trans ?_ (L_ge (by norm_num) (show (1:ℝ) ≤ 1.0555 by norm_num) (by norm_num))
  norm_num

theorem L62 : 0.03517 ≤ L 0.62 := by
  refine le_trans ?_ (L_ge (by norm_num) (show (1:ℝ) ≤ 1.0729 by norm_num) (by norm_num))
  norm_num

theorem L75 : 0.1303 ≤ L 0.75 := by
  refine le_trans ?_ (L_ge (by norm_num) (show (1:ℝ) ≤ 1.2978 by norm_num) (by norm_num))
  norm_num

theorem log1024 : log (10.24:ℝ) ≤ 2.327 := by
  rw [log_le_iff_le_exp (by norm_num),show (2.327:ℝ) = 1+1+0.327 by norm_num,
    exp_add,exp_add]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.327 by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show (0.327:ℝ) = 327/1000 by norm_num]
  refine le_trans ?_ (mul_le_mul (mul_self_le_mul_self (by norm_num) exp_one_gt_d9.le)
    h (by norm_num) (by positivity))
  norm_num

end Quantitative.Angle
#print axioms Quantitative.Angle.log_lower_at
#print axioms Quantitative.Angle.L61
#print axioms Quantitative.Angle.L62
#print axioms Quantitative.Angle.L75
#print axioms Quantitative.Angle.log1024
