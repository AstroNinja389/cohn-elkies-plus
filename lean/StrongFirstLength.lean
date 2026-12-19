import StrongLogBounds

/-! Lower bound for the model when only the first residual matters. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

def slopeY (r : ℝ) := 2-4/(9*(1+r))
def slopeZ (r : ℝ) := 1-4*r/(9*(1+r))

variable {r w Y Z : ℝ}

theorem slopes (hr : 0.92 ≤ r) (hr' : r ≤ 1) :
    0 < slopeY r ∧ slopeY r ≤ 16/9 ∧ 0 < slopeZ r ∧ slopeZ r ≤ 0.79 ∧
      112/81 ≤ slopeY r*slopeZ r := by
  have hp : 0 < 1+r := by linarith
  unfold slopeY slopeZ
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

theorem first_constant (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w) :
    0.0031 ≤ L w - 1/2 + log (slopeY r*slopeZ r)/2 + 2*log (10/9) := by
  obtain ⟨_,_,_,_,h⟩ := slopes hr hr'
  have h₁ : 0.13036 ≤ L 0.75 := by
    refine le_trans ?_ (L_ge (by norm_num) (show (1:ℝ) ≤ 1.29788 by norm_num) (by norm_num))
    norm_num
  have h₂ : 0.324048 ≤ log (112/81) := by
    refine le_trans ?_ (log_lower_at (by norm_num))
    norm_num
  have h₃ : 0.10536 ≤ log (10/9) := by
    refine le_trans ?_ (log_lower_at (by norm_num))
    norm_num
  have h₄ : L 0.75 ≤ L w := by unfold L; linarith [log_le_log (by norm_num) hw]
  linarith only [h₁,h₂,h₃,h₄,log_le_log (by norm_num) h]

theorem model_first (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hy : 0 < Y) (hz : 0 < Z) :
    L (A Y Z) + 0.0031 + entropy (slopeY r*(Y/w))/2 +
      entropy (slopeZ r*(Z/(r*w)))/2 ≤ model w r Y Z := by
  have hr₀ : 0 < r := by linarith
  have hw₀ : 0 < w := by linarith
  obtain ⟨ha,_,hb,_,_⟩ := slopes hr hr'
  have hh := deficit_eq hy hz hr₀ hw₀ hy 0 0
  unfold deficit at hh
  rw [div_self hy.ne',log_one] at hh
  have ht := ent_line (show (0:ℝ) < 10/9 by norm_num)
    (show 0 < ratio Y Z r w by unfold ratio; positivity)
  have he : slopeY r*(Y/w)/2 + slopeZ r*(Z/(r*w))/2 =
      Y/w + (Z/(r*w))/2 + 2*(1-10/9)*ratio Y Z r w := by
    unfold slopeY slopeZ ratio
    field_simp
    ring
  have hc := first_constant hr hr' hw
  rw [log_mul ha.ne' hb.ne'] at hc
  unfold entropy at hh ⊢
  rw [log_mul ha.ne' (by positivity),log_mul hb.ne' (by positivity),
    log_div hy.ne' hw₀.ne']
  rw [log_div hy.ne' hw₀.ne'] at hh
  unfold L at hc hh ⊢
  unfold entropy at ht
  linarith only [hh,ht,he,hc]

end Quantitative.Angle
#print axioms Quantitative.Angle.slopes
#print axioms Quantitative.Angle.first_constant
#print axioms Quantitative.Angle.model_first
