import StrongZPoles

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem pole_sum_step {b : ℝ} (hb : 2 < b) :
    1/b^3 ≤ 1/(8*(b-2)^2)-1/(8*(b+2)^2) := by
  have hp : 0 < b := by linarith
  have hn : 0 < b-2 := by linarith
  field_simp
  nlinarith

theorem pole_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, 1/(pole j)^3 ≤ 17/128 := by
  cases n with
  | zero => norm_num
  | succ n =>
    suffices ∑ j ∈ Finset.range (n+1), 1/(pole j)^3 ≤
        17/128 - 1/(8*(pole (n+1)-2)^2) from
      this.trans (sub_le_self _ (by positivity))
    induction n with
    | zero => norm_num [Finset.sum_range_succ,pole]
    | succ n ih =>
      have hh := pole_sum_step (b := pole (n+1)) (by unfold pole; push_cast; linarith)
      rw [Finset.sum_range_succ]
      have he : pole (n+1+1)-2 = pole (n+1)+2 := by unfold pole; push_cast; ring
      rw [he]
      linarith only [ih,hh]

theorem pole_scale (n : ℕ) :
    8/π * (∑ j ∈ Finset.range n, 1/(pole j)^3) ≤ 0.34 := by
  refine (mul_le_mul_of_nonneg_left (pole_sum n) (by positivity : 0 ≤ 8/π)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  linarith [pi_gt_d6]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.pole_scale
