import StrongBoxLoss

noncomputable section
open Real Set Quantitative.Central Quantitative.FourPoint
namespace Quantitative.Rectangle

theorem shift_log {w z : ℂ} (ha : 0 < z.re) :
    log (‖split w z‖/z.re) = log (1+(frequency w/z.re)^2)/2 := by
  have he : (‖split w z‖/z.re)^2 = 1+(frequency w/z.re)^2 := by
    rw [div_pow,Complex.sq_norm,Complex.normSq_apply,split_re,
      show (split w z).im = -frequency w by simp [split]]
    field_simp
  rw [← he,log_pow]
  push_cast
  ring

theorem shift_cost (w : ℂ) (ha : 0 < (Z w).re) :
    shiftCost (H w).re (split w (Z w)) =
      (H w).re-log (Z w).re + log (1+(frequency w/(Z w).re)^2)/2 := by
  rw [shiftCost,split_re,shift_log ha]

theorem exp_quarter : 0.775 ≤ exp (-0.25) := by
  have hh := Real.exp_bound' (x := 0.25) (by norm_num) (by norm_num) (by decide : 0 < 5)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  linarith

theorem tail_criterion {w : ℂ} (hw : w ∈ bottom)
    (ht : frequency w/(Z w).re ≤ 0.14) :
    shiftCost (H w).re (split w (Z w)) - rate (exp (-0.25)) ≤ -0.001 := by
  have hs : w.re ∈ span := hw.1.1
  have hp := span_pos hs
  have ha := Z_pos (box_strip hw.1)
  have he := box_loss hw.1
  rw [hw.2] at he
  have hb : (-(-1/2:ℝ))^2/(2*w.re^2) ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1]
  have hr : 0 ≤ frequency w/(Z w).re := by unfold frequency; positivity
  have hl := log_le_sub_one_of_pos (show 0 < 1+(frequency w/(Z w).re)^2 by positivity)
  rw [shift_cost w ha,rate,log_exp]
  linarith only [he,hb,hl,pow_le_pow_left₀ hr ht 2,exp_quarter]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.tail_criterion
