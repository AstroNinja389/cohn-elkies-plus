import StrongTangent

/-! Lower bounds on the deficit, keeping the contribution of the
second residual length. -/
noncomputable section
open Real
namespace Quantitative.Angle

variable {Y Z B H M w r : ℝ}

theorem second_length (hw : 0.75 ≤ w) (hM : 1/w ≤ M) (hY : 0 < Y)
    (hB : 0.5 ≤ B) (hB' : B ≤ 0.75) (hH : 0 ≤ H) (h : B ≤ Y+H) :
    entropy (B/0.75) - 0.055*(B/0.75) ≤
      entropy (Y/w) - 0.055*(Y/w) + log (Y/B)/2 + M*H := by
  have hw₀ : 0 < w := by linarith
  have hb : 0 < B := by linarith
  let t := B/0.75
  let d := 0.945-0.5/t
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 ≤ d := by
    unfold d
    rw [sub_nonneg, div_le_iff₀ ht]
    unfold t
    rw [show B/0.75 = 4*B/3 by ring]
    linarith
  have hd' : d ≤ 1 := by unfold d; linarith [show 0 < 0.5/t by positivity]
  have hdt : d*t ≤ 0.5 := by
    unfold d
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    unfold t
    rw [show B/0.75 = 4*B/3 by ring]
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hw₀.le) hd
  rw [add_div] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hdt
    (sub_nonneg.mpr ((div_le_one hw₀).mpr hw))
  have h₃ : d*(H/w) ≤ M*H := by
    calc
      _ ≤ H/w := mul_le_of_le_one_left (by positivity) hd'
      _ = 1/w*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hH
  have ht' : t * (0.75/w) = B/w := by unfold t; ring
  have h₄ : 0 ≤ d*(Y/w-t) + (1-0.75/w)/2 + M*H := by
    linarith only [h₁,h₂,h₃,congrArg (d * ·) ht']
  have he : d*(Y/w-t) = 0.945*(Y/w-t) + (1-(Y/w)/t)/2 := by
    unfold d
    field_simp
    ring
  rw [he] at h₄
  have h₅ := log_minor ht (div_pos hY hw₀)
  unfold t at h₄ h₅
  rw [log_div hb.ne' (by norm_num),log_div hY.ne' hw₀.ne'] at h₅
  unfold entropy
  rw [log_div hb.ne' (by norm_num),log_div hY.ne' hw₀.ne',log_div hY.ne' hb.ne']
  linarith only [h₄,h₅,log_minor hw₀ (show (0:ℝ) < 0.75 by norm_num)]

theorem deficit_line (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w) (hM : 1/w ≤ M)
    (hY : 0 < Y) (hZ : 0 < Z) (hB : 0.5 ≤ B) (hB' : B ≤ 0.75)
    (hH : 0 ≤ H) (h : B ≤ Y+H) :
    entropy (B/0.75) + 0.04875 - 0.055*(B/0.75) ≤ deficit Y Z B H r w M := by
  unfold deficit
  linarith only [second_length hw hM hY hB hB' hH h,
    linear_minor hr hr' (by linarith : 0 < w) hY hZ]

theorem deficit_split (hr : 0 < r) (hw : 0 < w) (hM : 1/w ≤ M)
    (hY : 0 < Y) (hZ : 0 < Z) (hB : 0 < B) (hH : 0 ≤ H) (h : B ≤ Y+H) :
    (entropy (Y/w) + entropy (Z/(r*w)) + entropy (B/w))/2 ≤ deficit Y Z B H r w M := by
  have hv : 0 < ratio Y Z r w := by unfold ratio; positivity
  have hh : H/w ≤ M*H := by
    rw [show H/w = 1/w * H by ring]
    exact mul_le_mul_of_nonneg_right hM hH
  have hb := div_le_div_of_nonneg_right h hw.le
  rw [add_div] at hb
  unfold deficit
  unfold entropy
  rw [log_div hY.ne' hw.ne', log_div hB.ne' hw.ne', log_div hY.ne' hB.ne']
  have he := ent_nonneg hv
  unfold entropy at he
  linarith only [he,hh,hb,show 0 ≤ H/w by positivity]

end Quantitative.Angle
#print axioms Quantitative.Angle.deficit_line
#print axioms Quantitative.Angle.deficit_split
