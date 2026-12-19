import StrongBarrier
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Real
namespace Quantitative.Rectangle

def fromEdges (s y : ℝ) :=
  barrier 9435 675 (exp (-6.283*(s-3.64))) y +
  barrier 3200 0 (exp (-6.283*(6.25-s))) y

private theorem decay {b x t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hx : x = (n:ℝ)+t) (hb : 0 < b)
    (h : 1 ≤ b*(2.71828^n * ∑ i ∈ Finset.range 6, t^i/(i.factorial:ℝ))) :
    exp (-x) ≤ b := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
    (show 2.71828 ≤ exp 1 by linarith [exp_one_gt_d9]) n
  rw [← exp_natCast_mul,mul_one] at he
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos x),hx,exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul he (sum_le_exp_of_nonneg ht 6) (by positivity) (exp_pos _).le) hb.le)

theorem left_comparison {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    fromEdges 4.3 y ≤ 418*y := by
  have h₁ : exp (-6.283*(4.3-3.64)) ≤ 0.01585 := by
    rw [neg_mul]
    apply decay 4 (show (0:ℝ) ≤ 0.14678 by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₂ : exp (-6.283*(6.25-4.3)) ≤ 0.000005 := by
    rw [neg_mul]
    apply decay 12 (show (0:ℝ) ≤ 0.25185 by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hl := barrier_bound (by norm_num : (0:ℝ) ≤ 9435) (by norm_num : (0:ℝ) ≤ 675)
    (exp_pos _).le h₁ (by norm_num) hy hu
  have hr := barrier_bound (by norm_num : (0:ℝ) ≤ 3200) le_rfl
    (exp_pos _).le h₂ (by norm_num) hy hu
  unfold fromEdges
  refine (add_le_add hl hr).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) hy

theorem right_comparison {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    fromEdges 5.3 y ≤ 21*y := by
  have h₁ : exp (-6.283*(5.3-3.64)) ≤ 0.00003 := by
    rw [neg_mul]
    apply decay 10 (show (0:ℝ) ≤ 0.42978 by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₂ : exp (-6.283*(6.25-5.3)) ≤ 0.00257 := by
    rw [neg_mul]
    apply decay 5 (show (0:ℝ) ≤ 0.96885 by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hl := barrier_bound (by norm_num : (0:ℝ) ≤ 9435) (by norm_num : (0:ℝ) ≤ 675)
    (exp_pos _).le h₁ (by norm_num) hy hu
  have hr := barrier_bound (by norm_num : (0:ℝ) ≤ 3200) le_rfl
    (exp_pos _).le h₂ (by norm_num) hy hu
  unfold fromEdges
  refine (add_le_add hl hr).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) hy

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.left_comparison
#print axioms Quantitative.Rectangle.right_comparison
