import StrongBoxIntegral
import StrongBoxRatio

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

def estimate (s y : ℝ) :=
  log (d s y/s^2)/2-log (1-part s y)+ceiling s y

theorem point_log {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    log (Z (point s y)).re =
      log (2*S s)+log s+log (1-part s y)-log (d s y)-log (C s+v y) := by
  have ha := span_pos hs
  have hb := S_pos hs
  have hc : 0 < 1-part s y := by linarith [(part_range hs hy).2]
  have hd := d_pos hs y
  have he := denom_positive hs hy
  rw [real_factor hs hy,log_div (by positivity) (by positivity),
    log_mul (by positivity) hc.ne',log_mul (by positivity) ha.ne',log_mul hd.ne' he.ne']
  ring

theorem G_initial {s : ℝ} (hs : s ∈ span) : G s 0 = log (2*S s) := by
  have h₀ : (H (point s 0)).re = log (Z (point s 0)).re := by
    rw [show point s 0 = ↑s by simp [point,Path.xy],H_line,Z_line]
  have hp := point_log hs (by norm_num [depths] : (0:ℝ) ∈ depths)
  rw [G,h₀,hp,show part s 0 = 0 by simp [part,u],sub_zero,log_one,
    show d s 0 = s^2 by simp [d],log_pow]
  push_cast
  ring

theorem H_estimate {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    (H (point s y)).re-log (Z (point s y)).re ≤ estimate s y := by
  have h := G_compare hs hy
  rw [G_initial hs,G] at h
  have := span_pos hs
  rw [point_log hs hy,estimate,log_div (d_pos hs _).ne' (by positivity),log_pow]
  push_cast
  linarith only [h]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.H_estimate
