import StrongTangent

/-! Entropy cost of a small harmonic mean. The two tangents (one
at each coordinate and one at the product) hold on the entire
positive quadrant. -/
noncomputable section
open Real
namespace Quantitative.Angle

theorem harmonic_mean {y z k : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (h : 2*k*y*z ≤ y+z) :
    2*entropy (1/k) ≤ entropy y + entropy z := by
  have hp : 0 < k := by linarith
  have he : k*(1/k) = 1 := by field_simp
  unfold entropy
  rw [log_div one_ne_zero hp.ne',log_one]
  rcases le_total (y+z) (2*(1/k)) with hl | hl
  · have h₁ := log_le_sub_one_of_pos (mul_pos hp hy)
    have h₂ := log_le_sub_one_of_pos (mul_pos hp hz)
    rw [log_mul hp.ne' hy.ne'] at h₁
    rw [log_mul hp.ne' hz.ne'] at h₂
    linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk)]
  · have h₁ := log_le_sub_one_of_pos (mul_pos (mul_pos hp hy) (mul_pos hp hz))
    rw [log_mul (by positivity) (by positivity),log_mul hp.ne' hy.ne',
      log_mul hp.ne' hz.ne'] at h₁
    linarith only [h₁,he,mul_le_mul_of_nonneg_left h hp.le,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk')]

theorem harmonic_input {Y Z r w a k : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hw : 0.75 ≤ w) (ha : A Y Z ≤ a)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (hka : k*a ≤ 1.38) :
    2*entropy (1/k) ≤ entropy (Y/w) + entropy (Z/(r*w)) := by
  have hr₀ : 0 < r := by linarith
  have hw₀ : 0 < w := by linarith
  have hk₀ : 0 < k := by linarith
  apply harmonic_mean (by positivity) (by positivity) hk hk'
  unfold A at ha
  rw [div_le_iff₀ (by positivity)] at ha
  have hy : 0.69 ≤ w*r := by nlinarith
  have hz : 0.69 ≤ w := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha hk₀.le,
    mul_le_mul_of_nonneg_right hka (add_pos hY hZ).le,
    mul_le_mul_of_nonneg_right hy hY.le,mul_le_mul_of_nonneg_right hz hZ.le]

theorem ent_decreasing {y z : ℝ} (hy : 0 < y) (h : y ≤ z) (hz : z ≤ 1) :
    entropy z ≤ entropy y := by
  have hp := hy.trans_le h
  have hh : z-y ≤ 1-y/z := by
    rw [le_sub_comm,div_le_iff₀ hp]
    nlinarith
  unfold entropy
  linarith [log_minor hp hy]

end Quantitative.Angle
#print axioms Quantitative.Angle.harmonic_mean
#print axioms Quantitative.Angle.harmonic_input
#print axioms Quantitative.Angle.ent_decreasing
