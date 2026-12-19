import StrongGlobalTheta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The possible loss in (33) occurs only very near the two
endpoints of the limiting arc. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Central

theorem rate_upper {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    rate x ≤ (1-x)^2/(2*x) := by
  have hh := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hx.le hu))
  rw [sinh_eq,neg_neg,exp_neg,exp_log hx] at hh
  have hl : (x-x⁻¹)/2 ≤ log x := by linarith
  unfold rate
  refine (sub_le_sub_left hl _).trans_eq ?_
  field_simp
  ring

theorem nearby {v : ℂ} {c ℓ : ℝ} (hc : c ≤ 3.05) (hl : ℓ ≤ 0.000990)
    (hy : 0 ≤ v.im) (hcircle : ‖v‖^2 = 1.44^2+2*c*v.im)
    (hsmall : v.im ≤ 0.42*ℓ*v.re^2) :
    ‖v‖ ≤ 1.5 := by
  have h₀ : v.re^2 ≤ ‖v‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg v.im]
  have h₁ := mul_le_mul_of_nonneg_right hc hy
  have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg v.re)
  by_contra! h
  have h₃ : (1.5:ℝ)^2 < ‖v‖^2 := by nlinarith
  linarith only [hcircle,hsmall,h₀,h₁,h₂,h₃]

theorem excess_bound {v : ℂ} {u c ℓ S : ℝ} (hc : c ≤ 3.05)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.000990) (hs : 9.951e-11 ≤ S)
    (hy : 0 ≤ v.im) (hcircle : ‖v‖^2 = 1.44^2+2*c*v.im)
    (hsmall : u < 1 → v.im ≤ 0.42*ℓ*v.re^2)
    (hu : 1-u ≤ 0.206*(ℓ*v.re)^2) :
    excess u ≤ 0.00113*S := by
  unfold excess
  split
  · rename_i h
    have hv := nearby hc hl' hy hcircle (hsmall h)
    have hw : |ℓ*v.re| ≤ 0.000990*1.5 := by
      rw [abs_mul,abs_of_nonneg hl]
      exact mul_le_mul hl' ((Complex.abs_re_le_norm v).trans hv) (abs_nonneg _) (by norm_num)
    have he : 1-u ≤ 4.55e-7 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [sq_abs] at hh
      linarith only [hu,hh]
    have hp : 0 < u := by linarith
    refine (rate_upper hp h.le).trans (le_trans (b := 1.04e-13) ?_ (by linarith only [hs]))
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,pow_le_pow_left₀ (sub_nonneg.mpr h.le) he 2]
  · linarith

end Quantitative.Central
#print axioms Quantitative.Central.rate_upper
#print axioms Quantitative.Central.excess_bound
