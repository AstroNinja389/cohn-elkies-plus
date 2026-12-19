import StrongTruncation
import Mathlib.Tactic.LinearCombination

/-! The two-coordinate conditional law on a sphere. The last coordinate
z lies in [-1,1]. We keep a whole interval away from the pole. -/
noncomputable section
open Real Set
namespace Quantitative.Code

def side (t : ℝ) := √(1-t^2)
def latitude (t u z : ℝ) := t*u + side t * side u * z

variable {a t u z s ε : ℝ}

theorem side_sq (ht : t ∈ Icc (-1 : ℝ) 1) : side t ^ 2 = 1-t^2 := by
  obtain ⟨hl,hu⟩ := ht
  exact sq_sqrt (by nlinarith)

theorem side_nonneg (t : ℝ) : 0 ≤ side t := sqrt_nonneg _

theorem side_anti (ha : 0 ≤ a) (hat : a ≤ t) : side t ≤ side a :=
  sqrt_le_sqrt (by nlinarith)

theorem latitude_sq (ht : t ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1) (z : ℝ) :
    1 - latitude t u z ^ 2 = (1-t^2)*(1-z^2) +
      (u * side t * z - t * side u)^2 := by
  unfold latitude
  linear_combination -(side u ^ 2 * z^2 + u^2 * z^2) * side_sq ht -
    ((1-t^2) * z^2 + t^2) * side_sq hu

theorem latitude_range (ht : t ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    (1-t^2)*(1-z^2) ≤ 1 - latitude t u z ^ 2 ∧ latitude t u z ^ 2 ≤ 1 := by
  have hh : (1-t^2)*(1-z^2) ≤ 1 - latitude t u z ^ 2 := by
    rw [latitude_sq ht hu]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨hh, sub_nonneg.mp (le_trans (by
    rw [← side_sq ht, ← side_sq hz]
    positivity) hh)⟩

theorem latitude_mono (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ u)
    (hu : u ≤ 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ latitude a u z ∧ latitude a u z ≤ latitude t u z := by
  obtain ⟨hz,hz'⟩ := hz
  have ha' := side_nonneg a
  have ht' := side_nonneg t
  have hu' := side_nonneg u
  have ht₀ := ha.trans hat
  have hu₀ := ht₀.trans ht
  have h₀ := sub_nonneg.mpr (side_anti ha hat)
  have h₁ : 2 * (side u * z) ≤ side a + side t := by
    linarith [mul_le_of_le_one_right hu' hz', side_anti ht₀ ht, side_anti ha hat]
  have h₂ := mul_le_mul_of_nonneg_left h₁ h₀
  have h₃ := mul_le_mul_of_nonneg_left (show t+a ≤ 2*u by linarith) (sub_nonneg.mpr hat)
  unfold latitude
  exact ⟨by positivity, by
    linarith only [h₂,h₃,side_sq (t := a) ⟨by linarith, by linarith⟩,
      side_sq (t := t) ⟨by linarith, by linarith⟩]⟩

theorem good_interval (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ 1)
    (he : 0 < ε) (he' : 5*ε ≤ 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b+ε ≤ 1-ε ∧ ∀ z ∈ Icc b (b+ε),
      1-latitude a u z ^ 2 ≤ (1-a^2)*(1-z^2+4*ε^2) := by
  have hu₀ := ha.trans hau
  have hx := mul_nonneg hu₀ (side_nonneg a)
  have hy := mul_nonneg ha (side_nonneg u)
  have hxy := mul_le_mul hau (side_anti ha hau) (side_nonneg u) hu₀
  obtain ⟨p,hp,hp',hpq⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ u * side a * p = a * side u := by
    rcases hx.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [mul_zero]; linarith⟩
    · exact ⟨_, div_nonneg hy hx, (div_le_one h).mpr hxy, mul_div_cancel₀ _ h.ne'⟩
  let b := min p (1-2*ε)
  have hb : 0 ≤ b := le_min hp (by linarith)
  have h₁ : b ≤ 1-2*ε := min_le_right _ _
  have h₂ : b ≤ p := min_le_left _ _
  have h₃ : p-2*ε ≤ b := le_min (by linarith) (by linarith)
  refine ⟨b,hb,by linarith,?_⟩
  rintro z ⟨hz,hz'⟩
  have haz : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hau.trans hu⟩
  rw [latitude_sq haz ⟨by linarith, hu⟩, ← hpq, ← mul_sub, mul_pow, mul_pow,
    side_sq haz]
  have h₄ : u^2 * (z-p)^2 ≤ 4*ε^2 :=
    le_trans (mul_le_of_le_one_left (sq_nonneg _) (show u^2 ≤ 1 by nlinarith))
      (by nlinarith [show -2*ε ≤ z-p by linarith, show z-p ≤ 2*ε by linarith])
  linarith only [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr
    (show a^2 ≤ 1 by nlinarith))]

end Quantitative.Code
#print axioms Quantitative.Code.latitude_range
#print axioms Quantitative.Code.latitude_mono
#print axioms Quantitative.Code.good_interval
