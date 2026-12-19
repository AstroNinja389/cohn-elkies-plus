import StrongSlitRatio

/-! The two angles differ from π/4 and π/6 by π/40 and π/66.
Only elementary small-angle estimates are needed. -/
noncomputable section
open Real
namespace Quantitative.Central

def ang : ℝ := 2*π/11
def center : ℝ := R*cos ang/sin ang
def half : ℝ := α*π/2
def tip : ℝ := α*R*cos half/sin half

theorem small_angles {x a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ b) (hb : b ≤ 1) :
    1-b^2/2-b^4*(5/96) ≤ cos x ∧ cos x ≤ 1-a^2/2+b^4*(5/96) ∧
    a-b^3/6-b^5/100 ≤ sin x ∧ sin x ≤ b-a^3/6+b^5/100 := by
  have hx := ha.trans hl
  have hp := hu.trans hb
  have hh : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hc := abs_le.mp (cos_bound hh)
  have hs := abs_le.mp (sin_bound hh)
  rw [abs_of_nonneg hx] at hc hs
  have h₂ := pow_le_pow_left₀ ha hl 2
  have h₃ := pow_le_pow_left₀ ha hl 3
  have h₄ (k : ℕ) := pow_le_pow_left₀ hx hu k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hc.1,hc.2,hs.1,hs.2,h₂,h₃,h₄ 2,h₄ 3,h₄ 4,h₄ 5,hl,hu]

theorem half_pos : 0 < sin half := by
  apply sin_pos_of_pos_of_lt_pi <;> unfold half α <;> linarith [pi_pos]

theorem tip_lower : 0.67643 ≤ tip := by
  obtain ⟨hc,_,_,hs⟩ := small_angles (x := π/40) (a := 3.141592/40) (b := 3.141593/40)
    (by norm_num) (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num)
  rw [tip,le_div_iff₀ half_pos,show half = π/4+π/40 by unfold half α; ring,
    sin_add,cos_add,sin_pi_div_four,cos_pi_div_four]
  unfold α R
  linarith only [mul_le_mul_of_nonneg_left hc (sqrt_nonneg 2),
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg 2),sqrt_nonneg 2]

theorem ang_pos : 0 < sin ang := by
  apply sin_pos_of_pos_of_lt_pi <;> unfold ang <;> linarith [pi_pos]

theorem center_bounds : 0 ≤ center ∧ center ≤ 2.243 := by
  have hc : 0 < cos ang := by
    apply cos_pos_of_mem_Ioo
    constructor <;> unfold ang <;> linarith [pi_pos]
  refine ⟨(div_pos (mul_pos R_pos hc) ang_pos).le,?_⟩
  obtain ⟨hl,hu,hs,_⟩ := small_angles (x := π/66) (a := 3.141592/66) (b := 3.141593/66)
    (by norm_num) (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num)
  have h₁ : 1.732 ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h₂ : √3 ≤ 1.733 := by rw [Real.sqrt_le_iff]; norm_num
  have h₃ : √3*cos (π/66) ≤ 1.733*0.998868 :=
    mul_le_mul h₂ (by linarith) (by linarith) (by norm_num)
  have h₄ : 1.732*0.04758 ≤ √3*sin (π/66) :=
    mul_le_mul h₁ (by linarith) (by norm_num) (sqrt_nonneg _)
  rw [center,div_le_iff₀ ang_pos,show ang = π/6+π/66 by unfold ang; ring,
    sin_add,cos_add,sin_pi_div_six,cos_pi_div_six]
  unfold R
  linarith only [hl,hs,h₃,h₄]

end Quantitative.Central
#print axioms Quantitative.Central.tip_lower
#print axioms Quantitative.Central.center_bounds
