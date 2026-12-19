import StrongSpectrum
import StrongSaddle

/-! The zero mode for a nonempty cell has no dependence on its sites or
period. Allow a localized contour shift at depth two with a small remainder. -/
noncomputable section
open Real MeasureTheory Filter
namespace Quantitative

def zeroMode (w : Weight) (d : ℕ) : ℝ :=
  (∫ s : ℝ, w d s * ((curve s)⁻¹ ^ (1 / 2 : ℂ)) ^ d).re

theorem scale_root {l : ℝ} (hl : 0 < l) (z : ℂ) :
    (l : ℂ) * (z * (l : ℂ) ^ 2)⁻¹ ^ (1 / 2 : ℂ) = z⁻¹ ^ (1 / 2 : ℂ) := by
  have he : (((l⁻¹) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ↑(l⁻¹) := by
    rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hn := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [mul_inv_rev, ← inv_pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.ofReal_mul_cpow (by positivity), he, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

theorem Cell.origin_eq (p : Cell) (hn : p.sites.Nonempty) (w : Weight) :
    p.coefficient w 1 0 = zeroMode w p.dim := by
  have amp : p.amplitude 0 = (p.sites.card : ℂ) := by
    simp [Cell.amplitude, Cell.character, Jacobi.phase]
  have hc : (p.sites.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hn).ne'
  have eq (z : ℂ) :
      p.dualTerm (p.reciprocal z) 0 = (z⁻¹ ^ (1 / 2 : ℂ)) ^ p.dim := by
    unfold Cell.dualTerm Cell.reciprocal
    rw [← mul_pow, scale_root p.side_pos, amp, Complex.norm_natCast, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    simp [Jacobi.weight, hc]
  simp only [Cell.coefficient, Cell.mode, Complex.ofReal_one, one_pow, one_mul, eq, zeroMode]

/-- A is the shifted saddle value. The inequality for A is the integrated
lower curvature bound 0.20, with h the displacement from depth two. -/
def LocalContour (d : ℕ) (Y a b C : ℝ) : Prop :=
  ∃ (φ : ℝ → ℂ) (A h slope : ℝ), Saddle.Shape φ A a b C ∧
    |slope| ≤ 1.6e-7 ∧ slope * h + 0.10 * h ^ 2 ≤ A ∧
    (∫ s : ℝ, Complex.exp (((d / 2 : ℝ) : ℂ) * φ s)).re ≤
      Y + exp (-1e-12 * (d / 2 : ℝ))

theorem origin_rate {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ Y : ℝ, LocalContour d Y a b C →
      exp (-7e-14 * (d / 2 : ℝ)) ≤ Y := by
  have ht : Tendsto (fun d : ℕ => √(d / 2 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [ht.eventually (Saddle.uniform ha hb hC (by norm_num : (0 : ℝ) < 3e-15)),
      eventually_ge_atTop (10 ^ 15)] with d hh hd
  intro Y hy
  obtain ⟨φ, A, h, slope, hs, hd₁, hd₂, hi⟩ := hy
  have hsq := pow_le_pow_left₀ (abs_nonneg slope) hd₁ 2
  rw [sq_abs] at hsq
  have hA : -6.4e-14 ≤ A := by nlinarith [sq_nonneg (h + 5 * slope)]
  have he := hh φ A hs
  rw [Real.sq_sqrt (by positivity)] at he
  have hd' : (10 : ℝ) ^ 15 ≤ d := by exact_mod_cast hd
  have hsmall : exp (-1e-12 * (d / 2 : ℝ)) ≤ exp (-7e-14 * (d / 2 : ℝ)) := by
    rw [exp_le_exp]; linarith
  have hlarge : 2 * exp (-7e-14 * (d / 2 : ℝ)) ≤ exp ((d / 2 : ℝ) * (A - 3e-15)) := by
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1])
      (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ (d : ℝ) by positivity)]
  linarith only [he, hi, hsmall, hlarge]

#print axioms Cell.origin_eq
#print axioms origin_rate
end Quantitative
