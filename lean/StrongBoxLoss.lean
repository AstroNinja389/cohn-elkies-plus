import StrongBoxEstimate
import StrongBoxSavings

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

theorem estimate_le {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    estimate s y ≤ y^2/(2*s^2) := by
  have hp := span_pos hs
  have hS := S_pos hs
  have ha := mul_le_mul_of_nonneg_right (part_saving hs hy) (trig hy).1
  have hb := mul_le_mul_of_nonneg_right (u_bounds hy).1 hS.le
  have hh : part s y+1.1*(part s y)^2+ceiling s y ≤ 0 := by
    unfold part ceiling
    field_simp
    linarith only [ha,hb]
  have hc : log (d s y/s^2) ≤ y^2/s^2 := by
    have := d_pos hs y
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    unfold d
    field_simp
    linarith
  unfold estimate
  rw [show y^2/(2*s^2) = (y^2/s^2)/2 by ring]
  linarith only [hc,hh,log_part (part_range hs hy).2]

theorem box_strip {w : ℂ} (hw : w ∈ box) : w ∈ strip := by
  show |w.im| < 2
  rw [abs_lt]
  constructor <;> linarith [hw.2.1,hw.2.2]

theorem box_loss {w : ℂ} (hw : w ∈ box) :
    (H w).re-log (Z w).re ≤ (-w.im)^2/(2*w.re^2) := by
  have hs : w.re ∈ span := hw.1
  have hy : -w.im ∈ depths := ⟨neg_nonneg.mpr hw.2.2,by linarith [hw.2.1]⟩
  have hh := (H_estimate hs hy).trans (estimate_le hs hy)
  rwa [show point w.re (-w.im) = w by simp [point,Path.xy]] at hh

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.box_loss
