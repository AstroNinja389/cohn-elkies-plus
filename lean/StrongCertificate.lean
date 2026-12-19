import StrongBound
import StrongTheta

/-! The quantitative theorem with explicit geometric and Fourier objects.
The missing analytic statement is the existence of a weight with the two
rates on all dense sequences. No estimation of either integral is assumed
in the proof of their exact relation. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Quantitative

def curve (s : ℝ) : ℂ :=
  if s = 0 then (π : ℂ) / 2 else
    ((2 * Real.tanh (π * s / 4) / s : ℝ) : ℂ) - Complex.I * Real.tanh (π * s / 4)

theorem curve_pos (s : ℝ) : 0 < (curve s).re := by
  have ht (x : ℝ) (hx : 0 < x) : 0 < Real.tanh x := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  unfold curve
  split
  · simp; positivity
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    rcases lt_or_gt_of_ne (by assumption : s ≠ 0) with hs | hs
    · have h : Real.tanh (π * s / 4) < 0 := by
        have h := ht (-(π * s / 4)) (by have := Real.pi_pos; nlinarith)
        rwa [Real.tanh_neg, neg_pos] at h
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos h) hs
    · exact div_pos (mul_pos two_pos (ht _ (by positivity))) hs

/-- The intended weight in dimension d is exp((d/2)(H(s)+P(s))). -/
abbrev Weight := ℕ → ℝ → ℂ

def physical (w : Weight) (p : Cell) : ℝ :=
  (∫ s : ℝ, w p.dim s * p.gaussianSum (curve s)).re

def spectral (w : Weight) (p : Cell) : ℝ :=
  (∫ s : ℝ, w p.dim s * p.dualTheta (p.reciprocal (curve s))).re

/-- Apply the exact Gaussian identity *before* integration. This avoids
having to exchange an infinite series with an integral in this step. -/
theorem integral_poisson (w : Weight) (p : Cell) :
    physical w p = p.intensity * spectral w p := by
  unfold physical spectral
  simp_rw [fun s => p.gaussian_poisson (curve_pos s),
    mul_left_comm _ (p.intensity : ℂ)]
  rw [MeasureTheory.integral_const_mul, Complex.re_ofReal_mul]

def AnalyticEstimate : Prop := ∃ w : Weight, DenseRates (physical w) (spectral w)

/-- The only input to the absolute bound is now an estimate for explicit
integrals on cubic cells. The relative bound also uses the LP root limit. -/
theorem strong_certificate (est : AnalyticEstimate) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  obtain ⟨w, hw⟩ := est
  exact packing_bound (integral_poisson w) hw

#print axioms curve_pos
#print axioms integral_poisson
#print axioms strong_certificate
end Quantitative
