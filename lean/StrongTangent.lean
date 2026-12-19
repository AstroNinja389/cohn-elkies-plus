import StrongMixed

/-! A single supporting line in place of minimizing over the second
normalized length in Appendix A. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

theorem ent_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ entropy t :=
  sub_nonneg.mpr (log_le_sub_one_of_pos ht)

theorem ent_line {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    log a + (1-a)*x ≤ entropy x := by
  have hh := ent_nonneg (mul_pos ha hx)
  unfold entropy at *
  rw [log_mul ha.ne' hx.ne'] at hh
  linarith

theorem log_minor {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    1-a/x ≤ log x - log a := by
  have h := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at h
  linarith

theorem line_constant {r : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1) :
    0.04875 ≤ 2*log (1+0.0275*(1+r)) + log (1-0.11*r)/2 := by
  let a := 1+0.0275*(1+r)
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < 1-0.11*r := by linarith
  have h₀ : (1.1025:ℝ) ≤ a^4*(1-0.11*r) := by
    have hh : (1.055:ℝ)^4 - 4*1.055^3*0.0275*(1-r) ≤ a^4 := by
      have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -0.0275*(1-r)/1.055 by rw [le_div_iff₀ (by norm_num)]; linarith) 4
      norm_num at h
      unfold a
      linarith only [h]
    have h₁ := mul_le_mul_of_nonneg_right hh hb.le
    nlinarith only [h₁, hr', mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  have hz : (0.0975:ℝ) ≤ log 1.1025 := by
    have hs := Real.hasSum_log_one_add (a := 0.1025) (by norm_num)
    have hh := hs.summable.sum_le_tsum (Finset.range 2) (fun _ _ => by positivity)
    rw [hs.tsum_eq] at hh
    norm_num [Finset.sum_range_succ] at hh
    linarith
  have hh := hz.trans (log_le_log (by norm_num) h₀)
  rw [log_mul (by positivity) hb.ne',log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  change _ ≤ 2*log a + _
  linarith

theorem linear_minor {r w Y Z : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1)
    (hw : 0 < w) (hY : 0 < Y) (hZ : 0 < Z) :
    0.04875-0.055*(Y/w) ≤ 2*entropy (ratio Y Z r w) + entropy (Z/(r*w))/2 := by
  have hr₀ : 0 < r := by linarith
  have hv : 0 < ratio Y Z r w := by unfold ratio; positivity
  have h₁ := ent_line (show 0 < 1+0.0275*(1+r) by positivity) hv
  have h₂ := ent_line (show 0 < 1-0.11*r by linarith) (show 0 < Z/(r*w) by positivity)
  have he : 2*(1-(1+0.0275*(1+r)))*ratio Y Z r w +
      (1-(1-0.11*r))*(Z/(r*w))/2 = -0.055*(Y/w) := by
    unfold ratio
    field_simp
    ring
  linarith only [h₁,h₂,he,line_constant hr hr']

end Quantitative.Angle
#print axioms Quantitative.Angle.ent_line
#print axioms Quantitative.Angle.line_constant
#print axioms Quantitative.Angle.linear_minor
