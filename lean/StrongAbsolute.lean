import StrongRadial

/-! A one-dimensional integrable majorant suffices for absolute
summability on every dual cubic lattice, regardless of the period. -/
noncomputable section
open Real MeasureTheory Filter
namespace Quantitative

def Regular (w : Weight) (d : ℕ) (t : ℝ) : Prop :=
  (∀ x, 0 ≤ x → AEStronglyMeasurable (radialIntegrand w d t x) volume) ∧
  ∃ g : ℝ → ℝ, Integrable g ∧ ∀ x, 0 ≤ x → ∀ s,
    ‖radialIntegrand w d t x s‖ ≤ g s * (1 / (1 + x)) ^ d

namespace Cell
variable (p : Cell)

private theorem summable_coord :
    Summable fun n : ℤ => 1 / (1 + ((n : ℝ) / p.side) ^ 2) := by
  have h := (Real.summable_one_div_int_pow.mpr (show 1 < 2 by decide)).mul_left
    (p.side ^ 2)
  apply h.of_norm_bounded_eventually
  filter_upwards [show ∀ᶠ n : ℤ in cofinite, n ≠ 0 from
    (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hs := p.side_pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity)]
  refine (one_div_le_one_div_of_le (sq_pos_of_ne_zero (div_ne_zero hn' hs.ne'))
    (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem summable_radial :
    Summable fun k : p.Freq => (1 / (1 + p.sqFreq k)) ^ p.dim := by
  let f : ℤ → ℝ := fun n => 1 / (1 + ((n : ℝ) / p.side) ^ 2)
  have hc : Summable fun n : ℤ => (f n : ℂ) :=
    Complex.summable_ofReal.mpr p.summable_coord
  have hp : Summable fun k : p.Freq => ∏ i, f (k i) := by
    apply Complex.summable_ofReal.mp
    simp_rw [Complex.ofReal_prod]
    exact (Jacobi.product_sum (fun _ : Fin p.dim => fun n => (f n : ℂ)) (fun _ => hc)).summable
  refine hp.of_nonneg_of_le (fun k => by have := p.sqFreq_nonneg k; positivity) ?_
  intro k
  have hk := p.sqFreq_nonneg k
  have he := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun _ : Fin p.dim => 1 / (1 + p.sqFreq k))
    (g := fun i => f (k i)) (fun _ _ => by positivity)
    (fun i _ => one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (p.coord_le k i) 1))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using he

theorem absolute_of_regular {w : Weight} {t : ℝ} (h : Regular w p.dim t) :
    p.Absolute w t := by
  obtain ⟨meas, g, hg, bound⟩ := h
  let f := fun k => (1 / (1 + p.sqFreq k)) ^ p.dim
  have dom (k : p.Freq) (s : ℝ) : ‖p.mode w t k s‖ ≤ g s * f k := by
    rw [p.mode_radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.mass_nonneg k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p.mass_le k)).trans
      (bound _ (p.sqFreq_nonneg k) s)
  have hi (k : p.Freq) : Integrable (p.mode w t k) := by
    apply (hg.mul_const (f k)).mono' _ (Eventually.of_forall (dom k))
    simp_rw [show p.mode w t k = fun s => (p.mass k : ℂ) *
      radialIntegrand w p.dim t (p.sqFreq k) s from funext (p.mode_radial w t k)]
    exact (meas _ (p.sqFreq_nonneg k)).const_mul _
  refine ⟨hi, (p.summable_radial.mul_left (∫ s, g s)).of_nonneg_of_le
    (fun k => integral_nonneg (fun _ => norm_nonneg _)) ?_⟩
  intro k
  have hle := integral_mono (hi k).norm (hg.mul_const (f k)) (dom k)
  rw [integral_mul_const] at hle
  exact hle

end Cell
#print axioms Cell.summable_radial
#print axioms Cell.absolute_of_regular
end Quantitative
