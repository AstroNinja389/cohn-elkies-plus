import StrongArcPhase
import StrongCentralScale

/-! The numerical margin on the limiting arc, from the analytic
Taylor bounds and the real-part estimate for the strip potential. -/
noncomputable section
open Real Quantitative.FourPoint
open Complex (I)
namespace Quantitative.Central

def localP (v φ U h₀ : ℂ) :=
  U-I*β*(scale*v)-γ*(scale*v)^2+height*(correction q scale v φ-h₀)

theorem scaled_norm {v : ℂ} (hv : ‖v‖ ≤ 4.91) : ‖(scale:ℂ)*v‖ ≤ 0.005 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos scale_pos]
  exact (mul_le_mul scale_bounds.2 hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem tiny {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    0.020*‖w‖^5 + 1e-24 - ((γ:ℂ)*w^2).re ≤ 0.00065*height := by
  have hh : -((γ:ℂ)*w^2).re ≤ ‖(γ:ℂ)*w^2‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,γ,abs_of_nonneg (by norm_num)] at hh
  unfold γ
  linarith only [hh,height_bounds.1,pow_le_pow_left₀ (norm_nonneg _) hw 5,
    pow_le_pow_left₀ (norm_nonneg _) hw 2]

theorem limiting_bound {v φ U h₀ z H : ℂ} {c : ℝ} (hc : c ≤ 3.05)
    (hy : 0 ≤ v.im) (hcircle : ‖v‖^2 = 1.44^2+2*c*v.im)
    (hv : ‖v‖ ≤ 4.91) (hp : ‖φ‖ ≤ 0.58) (hp₀ : φ.re = 0)
    (hor : 0.45348 ≤ h₀.re)
    (hu : U.re ≤ -(J+β)*((scale:ℂ)*v).im+1e-24)
    (ht : H.re-log (π/2)+1-2*z.re/π ≤
      (taylor C q (scale*v)).re + 0.020*‖(scale:ℂ)*v‖^5)
    (hz : 1-2*z.re/π ≤ 0.206*(scale*v.re)^2)
    (hs : 2*z.re/π < 1 → v.im ≤ 0.42*scale*v.re^2) :
    arcRate z (H+localP v φ U h₀).re ≤ -0.4352*height := by
  have h₁ := excess_bound hc scale_pos.le scale_bounds.2 height_bounds.1 hy hcircle hs hz
  have h₂ : 0 ≤ height := by linarith [height_bounds.1]
  have h₃ := limiting_phase (J := J) (q := q) (ℓ := scale) (S := height) rfl height_eq h₂ q_bounds.1 q_bounds.2
    scale_pos.le scale_bounds.2 hv hp hp₀
  have h₄ := mul_le_mul_of_nonneg_left hor h₂
  have h₅ := tiny (scaled_norm hv)
  have he (a : ℝ) (w : ℂ) : (I*a*w).re = -a*w.im := by
    rw [mul_assoc,Complex.I_mul_re,Complex.im_ofReal_mul,neg_mul]
  unfold arcRate localP
  simp only [Complex.add_re,Complex.sub_re,he,Complex.re_ofReal_mul] at h₃ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,hu,ht]

end Quantitative.Central
#print axioms Quantitative.Central.limiting_bound
