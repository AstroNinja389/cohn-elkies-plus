import StrongPhaseDerivative
import StrongRadialRemainder
import StrongLimitingArc

/-! The limiting central contour for the actual curve and the
primitive specified in (13). -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Central

structure Primitive (H : ℂ → ℂ) : Prop where
  origin : (H 0).re = log (π/2)
  diff : ∀ w, ‖w‖ ≤ 0.005 → HasDerivAt H (r w * deriv Z w) w

variable {H : ℂ → ℂ}

theorem Primitive.expansion (h : Primitive H) {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    (H w).re-log (π/2)+1-2*(Z w).re/π ≤ (taylor C q w).re + 0.020*‖w‖^5 := by
  let g (z : ℂ) := H z - (↑(2/π:ℝ):ℂ)*Z z - taylor C q z
  have hd (z : ℂ) (hz : ‖z‖ ≤ 0.005) :
      DifferentiableAt ℂ g z ∧ ‖deriv g z‖ ≤ 0.1*‖z‖^4 := by
    have hh : HasDerivAt g ((r z-(↑(2/π:ℝ):ℂ))*deriv Z z-cubicD z) z := by
      rw [sub_mul]
      exact ((h.diff z hz).sub (((Z_deriv hz).differentiableAt.hasDerivAt).const_mul
        (↑(2/π:ℝ):ℂ))).sub (taylor_deriv z)
    exact ⟨hh.differentiableAt,hh.deriv.symm ▸ derivative_error hz⟩
  have he := radial_remainder hw hd
  have hz : (Z 0).re = π/2 := by
    simpa [curve,Complex.div_ofNat_re] using congrArg Complex.re (Z_line 0)
  have ht : taylor C q 0 = 0 := by simp [taylor]
  unfold g at he
  rw [ht,sub_zero,Complex.sub_re,Complex.sub_re,Complex.sub_re,h.origin,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,hz,show (2/π)*(π/2) = 1 by field_simp,
    show 2/π*(Z w).re = 2*(Z w).re/π by ring] at he
  linarith only [he]

theorem Primitive.arc (h : Primitive H) {v φ U h₀ : ℂ} {c : ℝ} (hc : c ≤ 3.05)
    (hy : 0 ≤ v.im) (hcircle : ‖v‖^2 = 1.44^2+2*c*v.im)
    (hv : ‖v‖ ≤ 4.91) (hp : ‖φ‖ ≤ 0.58) (hp₀ : φ.re = 0)
    (hor : 0.45348 ≤ h₀.re)
    (hu : U.re ≤ -(J+β)*((scale:ℂ)*v).im+1e-24) :
    arcRate (Z (scale*v)) (H (scale*v)+localP v φ U h₀).re ≤ -0.4352*height := by
  have hw := scaled_norm hv
  obtain ⟨h₁,h₂⟩ := scaled_gain hy hw
  exact limiting_bound hc hy hcircle hv hp hp₀ hor hu (h.expansion hw) h₁ h₂

end Quantitative.Central
#print axioms Quantitative.Central.Primitive.expansion
#print axioms Quantitative.Central.Primitive.arc
