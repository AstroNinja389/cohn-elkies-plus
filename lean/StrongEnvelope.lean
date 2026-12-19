import StrongLogBounds
import StrongHarmonicMean
import StrongSecondLength

/-! Scalar information on one spherical rate used in Appendix A.
All radii in this file are squared radii. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

structure Envelope (F : ℝ → ℝ) : Prop where
  small : ∀ t, 0 ≤ t → t ≤ 0.5 → F t ≤ 0
  line : ∀ t, 0.5 < t → t ≤ 0.62 → F t ≤ 0.4545*(t-0.5)
  mid : ∀ t, 0.62 ≤ t → F t ≤ L t + 0.020
  above : ∀ t, 0.75 ≤ t → F t ≤ L t + 0.011
  high : ∀ t, 0.84 ≤ t → F t ≤ L t + 0.0031
  top : ∀ t, 1 ≤ t → F t ≤ L t + 0.0008

variable {F : ℝ → ℝ} {a B w : ℝ}

theorem L_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y := by
  unfold L
  linarith [log_le_log hx h]

theorem Envelope.low (h : Envelope F) (ha : 0.61 ≤ a) : F a ≤ L a + 0.023 := by
  rcases le_total 0.62 a with hh | hh
  · linarith [h.mid _ hh]
  have hl := log_minor (show 0 < a by linarith) (show (0:ℝ) < 0.61 by norm_num)
  have he : a-0.61 ≤ 1-0.61/a := by
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < a)]
    nlinarith
  have hc := L61
  unfold L at hc ⊢
  linarith [h.line a (by linarith) hh]

theorem Envelope.tiny (h : Envelope F) (ha : 0 ≤ a) (hu : a ≤ 0.61) : F a ≤ 0.05 := by
  rcases le_or_gt a 0.5 with hh | hh
  · linarith [h.small _ ha hh]
  · linarith [h.line a hh (by linarith)]

theorem Envelope.half (h : Envelope F) (hb : 0.5 < B) (hw : 0.75 ≤ w) :
    F B ≤ L B + entropy (B/w)/2 + 0.038 := by
  have hB : 0 < B := by linarith
  have hw₀ : 0 < w := by linarith
  rcases le_total 0.62 B with hh | hh
  · linarith [h.mid B hh,ent_nonneg (div_pos hB hw₀)]
  have he := ent_decreasing (div_pos hB hw₀)
    (div_le_div_of_nonneg_left hB.le (by norm_num) hw)
    ((div_le_one (by norm_num : (0:ℝ) < 0.75)).mpr (by linarith))
  have hi : L B + entropy (B/0.75)/2 = L 0.75 + 2*B/3 - 1/2 := by
    unfold L entropy
    rw [log_div hB.ne' (by norm_num)]
    ring
  linarith [h.line B hb hh,L75]

theorem Envelope.full (h : Envelope F) (hb : 0.5 < B) (hu : B ≤ 0.62) :
    F B + 0.0008 ≤ L B + entropy (B/0.75) + 0.04875 - 0.055*(B/0.75) := by
  have hB : 0 < B := by linarith
  have he : 0.017 ≤ entropy (0.62/0.75) := by
    have hh := log_lower_at (show (1:ℝ) ≤ 0.75/0.62 by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at hh
    unfold entropy
    rw [log_div (by norm_num) (by norm_num)]
    norm_num at hh ⊢
    linarith
  have hl := log_minor (show (0:ℝ) < 0.62 by norm_num) hB
  have hi : L B + entropy (B/0.75) - 0.055*(B/0.75) =
      L 0.62 + entropy (0.62/0.75) + 1.26*(B-0.62) - 0.055*(0.62/0.75)
        + (log 0.62-log B)/2 := by
    unfold L entropy
    rw [log_div hB.ne' (by norm_num),log_div (by norm_num : (0.62:ℝ) ≠ 0) (by norm_num : (0.75:ℝ) ≠ 0)]
    ring
  rw [show B/0.62 = 50*B/31 by ring] at hl
  have h₀ := L62
  rw [show (0.62:ℝ)/0.75 = 62/75 by norm_num] at hi he
  linarith only [h.line B hb hu, hu, he, hl, hi, h₀]

end Quantitative.Angle
#print axioms Quantitative.Angle.Envelope.low
#print axioms Quantitative.Angle.Envelope.half
#print axioms Quantitative.Angle.Envelope.full
