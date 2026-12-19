import StrongLogBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Quadratic bounds for logarithms in the interlacing calculation. -/
noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem log_right {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    log (1-x) ≤ -x-x^2/2 := by
  have hp : 0 < 1-x := by linarith
  have h := Angle.log_lower_at (show 1 ≤ (1-x)⁻¹ by
    rw [← one_div,le_div_iff₀ hp]; linarith)
  have he : ((1-x)⁻¹-1)/((1-x)⁻¹+1) = x/(2-x) := by
    have hd : 0 < 2-x := by linarith
    field_simp
    ring
  rw [he,log_inv] at h
  have hd : 0 < 2-x := by linarith
  have hl : x+x^2/2 ≤ 2*(x/(2-x)) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith only [pow_nonneg hx 3]
  have ha := div_nonneg hx hd.le
  linarith only [h,hl,pow_nonneg ha 3,pow_nonneg ha 5]

theorem log_left {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    -log (1-x) ≤ x+x^2/(2*(1-x)) := by
  let f (z : ℝ) := z+z^2/(2*(1-z))+log (1-z)
  let g (z : ℝ) := z^2/(2*(1-z)^2)
  have hd (z : ℝ) (hz : z ∈ Icc 0 x) : HasDerivAt f (g z) z := by
    have hh := (hasDerivAt_id' z).const_sub 1
    have hp : 0 < 1-z := by linarith [hz.2]
    have he := ((hasDerivAt_id' z).fun_add (((hasDerivAt_id' z).fun_pow 2).fun_div
      (hh.const_mul 2) (by positivity))).fun_add (hh.log hp.ne')
    convert he using 1
    unfold g
    norm_num
    field_simp
    ring
  rcases hx.eq_or_lt with he|hl
  · rw [← he]; norm_num
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hl
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  have hh := (eq_div_iff (sub_pos.mpr hl).ne').mp he
  have hp : 0 ≤ g z*(x-0) := mul_nonneg (by unfold g; positivity) (sub_pos.mpr hl).le
  rw [hh,show f 0 = 0 by simp [f]] at hp
  unfold f at hp
  linarith

end Quantitative.Lambert
#print axioms Quantitative.Lambert.log_left
#print axioms Quantitative.Lambert.log_right
