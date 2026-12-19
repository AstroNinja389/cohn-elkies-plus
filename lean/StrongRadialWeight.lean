import StrongLogBounds
import StrongThetaOrder

noncomputable section
open Real Quantitative.Angle
namespace Quantitative.FourPoint

def radialWeight (d : ℕ) (a r : ℝ) := exp (d*(log a/2-a*r/π))

variable {a b T t r δ η : ℝ} {d : ℕ}

theorem radial_zero (d : ℕ) (ha : 0 < a) : radialWeight d a 0 = a^(d/2 : ℝ) := by
  rw [radialWeight,rpow_def_of_pos ha]
  congr 1
  ring

theorem scalar_peak (ha : 0 < a) (ht : 0 < t) :
    L t + log a/2 ≤ a*t/π := by
  have hh := log_le_sub_one_of_pos (show 0 < 2*a*t/π by positivity)
  rw [log_div (by positivity) pi_pos.ne',log_mul (by positivity) ht.ne',
    log_mul (by norm_num) ha.ne'] at hh
  unfold L
  rw [log_div (by positivity) pi_pos.ne',log_mul (by norm_num) (by positivity),log_exp]
  rw [show 2*a*t/π = 2*(a*t/π) by ring] at hh
  linarith

theorem radial_near (d : ℕ) (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ r+δ)
    (he : a*δ ≤ π*η) : radialWeight d a r ≤ exp (d*(η-L t)) := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh : a*t/π ≤ a*r/π+η := by
    rw [add_comm,← sub_le_iff_le_add, ← sub_div,div_le_iff₀ pi_pos]
    linarith only [mul_le_mul_of_nonneg_left ht' ha.le,he]
  linarith only [hh,scalar_peak ha ht]

def tailRatio (d : ℕ) (b : ℝ) := exp (-(d:ℝ)*(1+b))

theorem radial_far (d : ℕ) (ha : 0 < a) (hu : 2*π*(2+b) ≤ a*r) :
    radialWeight d a r ≤ tailRatio d b * radialWeight d (a/2) r := by
  unfold radialWeight tailRatio
  rw [← exp_add,exp_le_exp,neg_mul,← mul_neg,← mul_add,log_div ha.ne' (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh : 2*(2+b) ≤ a*r/π := by rw [le_div_iff₀ pi_pos]; linarith
  rw [show a/2*r/π = (a*r/π)/2 by ring]
  linarith only [hh,log_two_lt_d9]

theorem tail_small (hd : 0 < d) (hb : 0 < b) :
    tailRatio d b ≤ 1/2 := by
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [tailRatio,neg_mul,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  nlinarith [exp_one_gt_two,exp_le_exp.mpr (show 1 ≤ (d:ℝ)*(1+b) by nlinarith)]

theorem tail_diagonal (d : ℕ) (ha : 0 < a) (hb : a ≤ b) :
    tailRatio d b * a^(d/2 : ℝ) ≤ 1 := by
  rw [tailRatio,rpow_def_of_pos ha,← exp_add,exp_le_one_iff]
  have h₁ : log a/2 ≤ 1+b := by linarith [log_le_sub_one_of_pos ha]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d)]

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.scalar_peak
#print axioms Quantitative.FourPoint.radial_near
#print axioms Quantitative.FourPoint.radial_far
#print axioms Quantitative.FourPoint.tail_small
#print axioms Quantitative.FourPoint.tail_diagonal
