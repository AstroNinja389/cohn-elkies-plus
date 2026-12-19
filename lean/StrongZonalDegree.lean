import StrongZonalWeights

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def slopeParam (t : ℝ) := t/(1+t^2)
def degreeParam (t : ℝ) := t^2/(1-t^2)

theorem slope_pos {t : ℝ} (ht : 0 < t) : 0 < slopeParam t := by unfold slopeParam; positivity

theorem degree_pos {t : ℝ} (ht : 0 < t) (hu : t < 1) : 0 < degreeParam t :=
  div_pos (by positivity) (by nlinarith)

theorem slope_identity {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    4*slopeParam t^2 = 1-1/(1+2*degreeParam t)^2 := by
  have he : 1+2*degreeParam t = (1+t^2)/(1-t^2) := by
    unfold degreeParam
    field_simp [show 1-t^2 ≠ 0 by nlinarith]
    ring
  rw [he,slopeParam,div_pow,div_pow]
  field_simp [show 1-t^2 ≠ 0 by nlinarith]
  ring

theorem b_floor (hn : 4 ≤ n) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : n*u < (k:ℝ)+1) :
    1-1/(1+2*u)^2 ≤ 4*b n (k+1) := by
  have h₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : ((n:ℝ)-2)*(1+2*u) ≤ gap n (k+1) := by unfold gap; push_cast; linarith
  have h₂ : ((n:ℝ)-4)*(1+2*u) ≤ gap n k := by unfold gap; linarith
  rw [b_id hn]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos (gap_pos hn _) (gap_pos hn _)) (by positivity),one_mul]
  have hp := mul_le_mul h₁ h₂ (mul_nonneg (by linarith) (by positivity)) (gap_pos hn _).le
  linarith only [hp]

theorem slope_le (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    slopeParam t^2 ≤ b n (⌊n*degreeParam t⌋₊+1) := by
  have hh := b_floor hn (degree_pos ht hu) (Nat.lt_floor_add_one _)
  linarith only [hh,slope_identity ht hu]

end Quantitative.Zonal
#print axioms Quantitative.Zonal.slope_le
