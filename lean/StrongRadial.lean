import StrongOrigin

/-! A frequency coefficient splits into a value of one radial integral
and a nonnegative factor bounded by one, for every cubic cell. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative

/-- x denotes squared frequency. -/
def radialIntegrand (w : Weight) (d : ℕ) (t x s : ℝ) : ℂ :=
  let z := (t : ℂ) ^ 2 * curve s
  w d s * (z⁻¹ ^ (1 / 2 : ℂ)) ^ d * Complex.exp (-π * z⁻¹ * x)

def radial (w : Weight) (d : ℕ) (t x : ℝ) : ℝ :=
  (∫ s, radialIntegrand w d t x s).re

namespace Cell
variable (p : Cell)

def mass (k : p.Freq) : ℝ := ‖p.amplitude k‖ ^ 2 / (p.sites.card : ℝ) ^ 2
def sqFreq (k : p.Freq) : ℝ := ∑ i, ((k i : ℝ) / p.side) ^ 2

theorem mass_nonneg (k : p.Freq) : 0 ≤ p.mass k := by unfold mass; positivity

theorem mass_le (k : p.Freq) : p.mass k ≤ 1 := by
  have hp (x : ℝ) (n : ℤ) : ‖Jacobi.phase x n‖ = 1 := by
    unfold Jacobi.phase
    rw [show 2 * (π : ℂ) * (Complex.I * x) * n =
      ((2 * π * x * n : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have he : ‖p.amplitude k‖ ≤ (p.sites.card : ℝ) := by
    unfold amplitude
    refine (norm_sum_le _ _).trans ?_
    simp [character, norm_prod, hp]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)

theorem sqFreq_nonneg (k : p.Freq) : 0 ≤ p.sqFreq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_le (k : p.Freq) (i : Fin p.dim) :
    ((k i : ℝ) / p.side) ^ 2 ≤ p.sqFreq k :=
  Finset.single_le_sum (f := fun j => ((k j : ℝ) / p.side) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem sqFreq_pos {k : p.Freq} (hk : k ≠ 0) : 0 < p.sqFreq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have h : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (div_ne_zero h p.side_pos.ne')) (p.coord_le k i)

private theorem dual_gaussian (z : ℂ) (k : p.Freq) :
    (∏ i, Jacobi.weight (p.reciprocal z) (k i)) =
      Complex.exp (-π * z⁻¹ * p.sqFreq k) := by
  unfold Jacobi.weight sqFreq reciprocal
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  rw [mul_inv_rev, div_pow]
  ring

theorem mode_radial (w : Weight) (t : ℝ) (k : p.Freq) (s : ℝ) :
    p.mode w t k s = (p.mass k : ℂ) * radialIntegrand w p.dim t (p.sqFreq k) s := by
  unfold mode dualTerm radialIntegrand mass
  rw [p.dual_gaussian, ← mul_pow]
  unfold reciprocal
  rw [scale_root p.side_pos]
  push_cast
  ring

theorem coefficient_radial (w : Weight) (t : ℝ) (k : p.Freq) :
    p.coefficient w t k = p.mass k * radial w p.dim t (p.sqFreq k) := by
  unfold coefficient radial
  simp_rw [p.mode_radial]
  rw [integral_const_mul, Complex.re_ofReal_mul]

/-- A ball of radius R in the reciprocal lattice is inside an integer box.
Constants need not be uniform in the period or dimension. -/
theorem grid {R : ℝ} (hR : 1 ≤ R) :
    ∃ B : Finset p.Freq, (∀ k, p.sqFreq k ≤ R ^ 2 → k ∈ B) ∧
      (B.card : ℝ) ≤ ((2 * p.side + 3) * R) ^ p.dim := by
  let b := ⌈R * p.side⌉₊
  let S := Finset.Icc (-(b : ℤ)) b
  have hr : 0 < R := by linarith
  have hs := p.side_pos
  refine ⟨Fintype.piFinset (fun _ : Fin p.dim => S), ?_, ?_⟩
  · intro k hk
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := sq_le_sq.mp ((p.coord_le k i).trans hk)
    rw [abs_div, abs_of_pos hr, abs_of_pos hs, div_le_iff₀ hs] at hi
    have hu : |(k i : ℝ)| ≤ (b : ℝ) := hi.trans (Nat.le_ceil _)
    apply Finset.mem_Icc.mpr
    exact_mod_cast abs_le.mp hu
  · have hc : S.card = 2 * b + 1 := by
      unfold S
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset]
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast
    have hb : (b : ℝ) < R * p.side + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith

theorem row_bound {R K : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) {f : ℝ → ℝ}
    (fp : ∀ x, 0 ≤ x → 0 ≤ f x) (hi : ∀ x, 0 ≤ x → f x ≤ K / R ^ p.dim)
    (supp : ∀ x, R ^ 2 < x → f x = 0) :
    Summable (fun k => p.mass k * f (p.sqFreq k)) ∧
    ∑' k, p.mass k * f (p.sqFreq k) ≤ (2 * p.side + 3) ^ p.dim * K := by
  obtain ⟨B, hB, hcard⟩ := p.grid hR
  let g := fun k => p.mass k * f (p.sqFreq k)
  have he : HasSum g (∑ k ∈ B, g k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    have hx : R ^ 2 < p.sqFreq k := lt_of_not_ge (fun hh => hk (hB k hh))
    simp [g, supp _ hx]
  have hr : 0 < R := by linarith
  refine ⟨he.summable, he.tsum_eq.le.trans ?_⟩
  refine (Finset.sum_le_card_nsmul B g (K / R ^ p.dim) ?_).trans ?_
  · intro k _
    exact (mul_le_of_le_one_left (fp _ (p.sqFreq_nonneg k)) (p.mass_le k)).trans
      (hi _ (p.sqFreq_nonneg k))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K / R ^ p.dim)).trans_eq ?_
    rw [mul_pow]
    field_simp

end Cell
#print axioms Cell.row_bound
#print axioms Cell.coefficient_radial
#print axioms Cell.mass_le
end Quantitative
