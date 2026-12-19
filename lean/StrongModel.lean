import StrongEnvelope

/-! A lower bound on the nonsingular model that works up to both
axes, with no bound on the upper radius. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

variable {r w Y Z : ℝ}

theorem omega_bound (hr : 0.92 ≤ r) (hw : 0 < w) :
    0.58 + log w - log 0.75 ≤ omegaAt w r := by
  have hr₀ : 0 < r := by linarith
  have hh : 0.5/(r/(1+r)) ≤ 1.044 := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have ht := log_minor (show 0 < r/(1+r) by positivity) (show (0:ℝ) < 0.5 by norm_num)
  rw [show (0.5:ℝ) = 2⁻¹ by norm_num,log_inv] at ht
  rw [show (0.5:ℝ) = 2⁻¹ by norm_num] at hh
  have he : log (4*exp 1*w/π) = 2*L 0.75 + log 2 + log w - log 0.75 := by
    unfold L
    rw [show (4:ℝ) = 2*2 by norm_num]
    simp (disch := positivity) only [log_div,log_mul]
    ring
  unfold omegaAt
  rw [he]
  linarith only [L75,log_two_gt_d9,hh,ht]

theorem model_base (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0 < w)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hx : 0 < Y+Z) :
    0.03 + (log w-log 0.75) + 0.45*(Y/w) ≤ model w r Y Z := by
  have hr₀ : 0 < r := by linarith
  let v := (Y+Z)/(w*(1+r))
  have hv : 0 < v := by unfold v; positivity
  have hl := ent_line (show (0:ℝ) < 1.2 by norm_num) hv
  unfold entropy at hl
  have hc : 0.18 ≤ log 1.2 := by
    refine le_trans ?_ (log_lower_at (by norm_num))
    norm_num
  have hu : v + 0.45*(Y/w) ≤ Y/w + Z/(2*r*w) := by
    have h₁ : Y/(w*(1+r)) ≤ 0.55*(Y/w) := by
      field_simp
      nlinarith
    have h₂ : Z/(w*(1+r)) ≤ Z/(2*r*w) := by
      apply div_le_div_of_nonneg_left hz (by positivity)
      nlinarith
    unfold v
    rw [add_div]
    linarith
  change _ ≤ omegaAt w r - 7/2 + Y/w + Z/(2*r*w) + 2*v - (5/2)*log v
  linarith only [omega_bound hr hw,hu,hl,hc]

theorem model_small {F : ℝ → ℝ} (hf : Envelope F)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hx : 0 < Y+Z) (ha : A Y Z ≤ 0.61) :
    F (A Y Z) + log (2*max Y 0.5)/2 ≤ model w r Y Z := by
  have hw₀ : 0 < w := by linarith
  have hp : 0 ≤ A Y Z := by unfold A; positivity
  have h₀ := model_base hr hr' hw₀ hy hz hx
  have h₁ := hf.tiny hp ha
  have h₂ := log_le_log (by norm_num) hw
  have h₃ : 0 ≤ Y/w := by positivity
  rcases le_total Y 0.5 with hu | hu
  · rw [max_eq_right hu,show (2:ℝ)*0.5 = 1 by norm_num,log_one]
    rcases le_or_gt (A Y Z) 0.5 with hh | hh
    · linarith only [h₀,h₂,h₃,hf.small _ hp hh]
    have hY : 0.125 < Y := by
      unfold A at hh
      rw [lt_div_iff₀ hx] at hh
      by_contra! hle
      nlinarith
    have hq : 0.025 ≤ 1-0.75/w + 0.45*(Y/w) := by
      field_simp
      linarith
    linarith only [h₀,h₁,hq,log_minor hw₀ (show (0:ℝ) < 0.75 by norm_num)]
  · have hY : 0 < Y := by linarith
    rw [max_eq_left hu,log_mul (by norm_num) hY.ne']
    have hq := log_le_sub_one_of_pos (show 0 < 0.75*(Y/w) by positivity)
    rw [log_mul (by norm_num) (by positivity),log_div hY.ne' hw₀.ne'] at hq
    linarith only [h₀,h₁,h₂,h₃,hq,log_two_lt_d9]

end Quantitative.Angle
#print axioms Quantitative.Angle.model_base
#print axioms Quantitative.Angle.model_small
