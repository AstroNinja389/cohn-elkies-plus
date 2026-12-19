import StrongFirstLength
import StrongEnvelope

noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

variable {F : ℝ → ℝ} {Y Z r w : ℝ}

theorem first_payment (h : Envelope F) (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hy : 0 < Y) (hz : 0 < Z) (ha : 0.61 ≤ A Y Z) :
    F (A Y Z) ≤ model w r Y Z := by
  have hr₀ : 0 < r := by linarith
  have hw₀ : 0 < w := by linarith
  obtain ⟨hp,hp',hq,hq',_⟩ := slopes hr hr'
  have hf := model_first hr hr' hw hy hz
  have h₁ : 0 < slopeY r*(Y/w) := by positivity
  have h₂ : 0 < slopeZ r*(Z/(r*w)) := by positivity
  have h₃ := ent_nonneg h₁
  have h₄ := ent_nonneg h₂
  rcases le_total 0.84 (A Y Z) with hh | hh
  · linarith only [hf,h₃,h₄,h.high _ hh]
  have h₅ : 0.04 ≤ entropy 0.72 := by
    refine le_trans ?_ (entropy_lower (by norm_num) (by norm_num))
    norm_num
  rcases le_total Z 0.56 with hu | hu
  · have hi : slopeZ r*(Z/(r*w)) ≤ 0.72 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    linarith only [hf,h₃,h₅,ent_decreasing h₂ hi (by norm_num),h.low ha]
  rcases le_total (A Y Z) 0.75 with hl | hl
  · have hu' : Y ≤ 0.30 := by
      unfold A at hl
      rw [div_le_iff₀ (by positivity)] at hl
      by_contra! hY
      nlinarith
    have hi : slopeY r*(Y/w) ≤ 0.72 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    linarith only [hf,h₄,h₅,ent_decreasing h₁ hi (by norm_num),h.low ha]
  · have hu' : Y ≤ 0.336 := by
      unfold A at hh
      rw [div_le_iff₀ (by positivity)] at hh
      by_contra! hY
      nlinarith
    have hi : slopeY r*(Y/w) ≤ 0.8 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    have ht : 0.02 ≤ entropy 0.8 := by
      refine le_trans ?_ (entropy_lower (by norm_num) (by norm_num))
      norm_num
    linarith only [hf,h₄,ht,ent_decreasing h₁ hi (by norm_num),h.above _ hl]

theorem model_pair (hr : 0 < r) (hw : 0 < w) (hy : 0 < Y) (hz : 0 < Z) :
    L (A Y Z) + L Y ≤ model w r Y Z := by
  have hh := deficit_eq hy hz hr hw hy 0 0
  unfold deficit at hh
  rw [div_self hy.ne',log_one] at hh
  linarith only [hh,ent_nonneg (show 0 < ratio Y Z r w by unfold ratio; positivity),
    ent_nonneg (div_pos hy hw),ent_nonneg (div_pos hz (mul_pos hr hw))]

end Quantitative.Angle
#print axioms Quantitative.Angle.first_payment
#print axioms Quantitative.Angle.model_pair
