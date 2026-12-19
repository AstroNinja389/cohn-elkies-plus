import StrongLogBounds

noncomputable section
open Real
namespace Quantitative.Angle

theorem L_chord {x : ℝ} (hx : 0.62 ≤ x) (hu : x ≤ 0.75) :
    0.03517 + 0.72*(x-0.62) ≤ L x := by
  have hp : 0 < x := by linarith
  have h₀ : 1 ≤ x/0.62 := (one_le_div (by norm_num)).mpr hx
  have h₁ := log_lower_at h₀
  have he : (x/0.62-1)/(x/0.62+1) = (x-0.62)/(x+0.62) := by
    field_simp
  rw [he,log_div hp.ne' (by norm_num)] at h₁
  have h₂ : 0.72*(x-0.62) ≤ (x-0.62)/(x+0.62) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht : 0 ≤ (x-0.62)/(x+0.62) := by positivity
  have hh := L62
  unfold L at hh ⊢
  linarith only [hh,h₁,h₂,pow_nonneg ht 3,pow_nonneg ht 5]

theorem exp_nat_lower (n : ℕ) : 2.71^n ≤ exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (show 2.71 ≤ exp 1 by linarith [exp_one_gt_d9]) n
  rwa [← exp_natCast_mul,mul_one] at h

theorem rem75 {g : ℝ → ℝ} (h : Remainder g) {x : ℝ} (hx : 0.75 ≤ x) :
    g x ≤ 0.011 := by
  refine (h.low x (by linarith)).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he := (exp_nat_lower 6).trans (exp_le_exp.mpr (show ((6:ℕ):ℝ) ≤ 8*x by push_cast; linarith))
  linarith

theorem rem84 {g : ℝ → ℝ} (h : Remainder g) {x : ℝ} (hx : 0.84 ≤ x) :
    g x ≤ 0.0031 := by
  refine (h.middle x (by linarith)).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have ht := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.72 by norm_num) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have he := mul_le_mul (exp_nat_lower 6) ht (by norm_num) (exp_pos _).le
  rw [← exp_add] at he
  push_cast at he
  linarith only [he.trans (exp_le_exp.mpr (show 6+18/25 ≤ 8*x by linarith))]

theorem rem100 {g : ℝ → ℝ} (h : Remainder g) {x : ℝ} (hx : 1 ≤ x) :
    g x ≤ 0.0008 := by
  refine (h.middle x (by linarith)).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he := (exp_nat_lower 8).trans (exp_le_exp.mpr (show ((8:ℕ):ℝ) ≤ 8*x by push_cast; linarith))
  linarith

end Quantitative.Angle
#print axioms Quantitative.Angle.L_chord
#print axioms Quantitative.Angle.rem75
#print axioms Quantitative.Angle.rem84
#print axioms Quantitative.Angle.rem100
