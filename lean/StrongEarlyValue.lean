import StrongAxisValue

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

def threshold : ℝ := 1-4e-7

theorem threshold_pos : 0 < threshold := by norm_num [threshold]

theorem peak_lower {X : ℝ} (hl : threshold ≤ X) (hu : X ≤ 1+4e-7) :
    -1e-12 ≤ peak X := by
  have hp := threshold_pos.trans_le hl
  have hh := one_sub_inv_le_log_of_pos hp
  have hx : |X-1| ≤ 4e-7 := by
    unfold threshold at hl
    rw [abs_le]; constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hs
  unfold peak
  unfold threshold at hl
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs,hl,mul_le_mul_of_nonneg_right hh hp.le,inv_mul_cancel₀ hp.ne']

theorem shift_identity {X : ℝ} (hp : 0 < X) : weightShift X + log (π/2) = 1+log X := by
  rw [weightShift,add_assoc,← log_mul (by positivity) (by positivity),
    show (2*X/π)*(π/2) = X by field_simp]

theorem axis_gap {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.002) :
    0 ≤ 1-2*axisZ y/π ∧ 1-2*axisZ y/π ≤ 0.0011 := by
  obtain ⟨hl,hh⟩ := axisZ_near hy hu
  constructor
  · rw [sub_nonneg,div_le_iff₀ pi_pos]; linarith
  rw [sub_le_comm,le_div_iff₀ pi_pos]
  linarith [pi_gt_d6]

theorem early_value {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1e-10)
    (T : ℝ → ℝ) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 0.002) (hl : threshold ≤ T y)
    (ht : T y < 1+4*δ) : -4.9e-10 ≤ value (test δ) T y := by
  have hp := threshold_pos.trans_le hl
  have hh := peak_lower hl (by linarith)
  have he : 0 ≤ axisH y-log (π/2)+1-2*axisZ y/π :=
    H_axis hy.1 (by linarith [hy.2])
  obtain ⟨hg,hg'⟩ := axis_gap hy.1 hy.2
  have hi := mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 4e-7)
  have hm := mul_le_mul_of_nonneg_right hl hg
  have hn := mul_le_mul hu hy.2 hy.1 (by norm_num)
  rw [value_eq (by rw [abs_of_nonneg hy.1]; linarith [hy.2])]
  unfold threshold at hm
  unfold peak at hh
  have hw := shift_identity hp
  simp only [div_eq_mul_inv] at he hi hm hw ⊢
  linarith only [hh,he,hi,hm,hn,mul_nonneg hd.le (sq_nonneg y),hw]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.early_value
