import StrongCertificate

/-! Termwise Fourier expansion for any real spatial dilation, with the
absolute-integrability requirement stated before the exchange. -/
noncomputable section
open Real MeasureTheory Filter
namespace Quantitative
namespace Cell
abbrev Freq (p : Cell) := Fin p.dim → ℤ

variable (p : Cell) (w : Weight) (t : ℝ)

def mode (k : p.Freq) (s : ℝ) : ℂ :=
  w p.dim s * p.dualTerm (p.reciprocal ((t : ℂ) ^ 2 * curve s)) k

def coefficient (k : p.Freq) : ℝ := (∫ s, p.mode w t k s).re

def scaledPhysical : ℝ :=
  (∫ s : ℝ, w p.dim s * p.gaussianSum ((t : ℂ) ^ 2 * curve s)).re

structure Absolute : Prop where
  integrable : ∀ k, Integrable (p.mode w t k)
  series : Summable (fun k => ∫ s, ‖p.mode w t k s‖)

theorem coefficient_sum (ha : p.Absolute w t) :
    HasSum (p.coefficient w t)
      (∫ s, w p.dim s * p.dualTheta (p.reciprocal ((t : ℂ) ^ 2 * curve s))).re := by
  have hh := Complex.hasSum_re (hasSum_integral_of_summable_integral_norm
    (F := p.mode w t) ha.integrable ha.series)
  unfold coefficient
  simpa only [mode, dualTheta, tsum_mul_left] using hh

theorem scaled_poisson (ht : 0 < t) (ha : p.Absolute w t) :
    p.scaledPhysical w t = p.intensity * ∑' k, p.coefficient w t k := by
  have hp (s : ℝ) : 0 < ((t : ℂ) ^ 2 * curve s).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact mul_pos (pow_pos ht _) (curve_pos s)
  rw [(p.coefficient_sum w t ha).tsum_eq]
  unfold scaledPhysical
  simp_rw [fun s => p.gaussian_poisson (hp s), mul_left_comm _ (p.intensity : ℂ)]
  rw [MeasureTheory.integral_const_mul, Complex.re_ofReal_mul]

theorem spectral_series (ha : p.Absolute w 1) :
    HasSum (p.coefficient w 1) (spectral w p) := by
  have h := p.coefficient_sum w 1 ha
  simpa only [Complex.ofReal_one, one_pow, one_mul, spectral] using h

end Cell
#print axioms Cell.coefficient_sum
#print axioms Cell.scaled_poisson
#print axioms Cell.spectral_series
end Quantitative
