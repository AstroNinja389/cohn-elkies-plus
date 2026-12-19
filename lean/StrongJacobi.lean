import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import StrongPacking

/-! Gaussian Poisson summation on cubic lattices. The parameter a is the
reciprocal Gaussian parameter in units of the period. -/
noncomputable section
open Real Complex Filter Topology
open scoped ComplexConjugate
namespace Quantitative.Jacobi
variable {d : ℕ}

theorem product_sum (f : Fin d → ℤ → ℂ) (hf : ∀ i, Summable (f i)) :
    HasSum (fun n : Fin d → ℤ => ∏ i, f i (n i)) (∏ i, ∑' k, f i k) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Fin.prod_univ_succ (fun i => ∑' k, f i k)]
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).hasSum_iff.mp
    have tail := ih (fun i => f i.succ) (fun i => hf i.succ)
    let g : (Fin d → ℤ) → ℂ := fun n => ∏ i : Fin d, f i.succ (n i)
    have hfg := summable_mul_of_summable_norm (f := f 0) (g := g)
      (hf 0).norm tail.summable.norm
    have h := (hf 0).hasSum.mul (g := g) tail hfg
    refine h.congr_fun ?_
    rintro ⟨k, n⟩
    simp [Fin.prod_univ_succ, Fin.consEquiv, g]

private theorem quadratic {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable fun k : ℤ => Complex.exp (-π * a * (k : ℂ) ^ 2 + b * k) := by
  have hn : (-π * a).re < 0 := by
    rw [neg_mul, neg_re, re_ofReal_mul]
    exact neg_neg_of_pos (mul_pos Real.pi_pos ha)
  have h := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hn b (-2)).isBigO
  simpa [Function.comp_def] using summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (h.comp_tendsto Int.tendsto_coe_cofinite)

def phase (t : ℝ) (k : ℤ) := Complex.exp (2 * π * (I * t) * k)
def weight (a : ℂ) (k : ℤ) := Complex.exp (-π * a * (k : ℂ) ^ 2)
def shifted (a : ℂ) (t : ℝ) (n : ℤ) := Complex.exp (-π / a * ((n : ℂ) - t) ^ 2)

theorem phase_sub (x y : ℝ) (k : ℤ) :
    phase (x - y) k = phase x k * conj (phase y k) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Complex.ofReal_sub]
  ring

variable {a : ℂ}

theorem dual_summable (ha : 0 < a.re) (t : ℝ) :
    Summable (fun k : ℤ => weight a k * phase t k) := by
  simpa only [weight, phase, Complex.exp_add] using quadratic ha (2 * π * (I * t))

theorem shifted_summable (ha : 0 < a.re) (t : ℝ) : Summable (shifted a t) := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have hi : 0 < a⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos ha (Complex.normSq_pos.mpr hn)
  refine ((quadratic hi (2 * π / a * t)).mul_left
    (Complex.exp (-π / a * (t : ℂ) ^ 2))).congr ?_
  intro n
  unfold shifted
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Scalar Poisson summation with an arbitrary real shift. -/
theorem one_dim (ha : 0 < a.re) (t : ℝ) :
    ∑' n, shifted a t n =
      a ^ (1 / 2 : ℂ) * ∑' k, weight a k * phase t k := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have hs : a ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn)
  have eq := Complex.tsum_exp_neg_quadratic ha (I * t)
  rw [show I * (I * (t : ℂ)) = -t by rw [← mul_assoc, I_mul_I, neg_one_mul]] at eq
  simp only [← sub_eq_add_neg, Complex.exp_add] at eq
  unfold shifted weight phase
  rw [eq, ← mul_assoc, mul_one_div_cancel hs, one_mul]

def kernel (a : ℂ) (u : Fin d → ℝ) :=
  ∑' n : Fin d → ℤ, ∏ i, shifted a (u i) (n i)

theorem transform (ha : 0 < a.re) (u : Fin d → ℝ) :
    HasSum (fun k : Fin d → ℤ =>
      (a ^ (1 / 2 : ℂ)) ^ d * ∏ i, (weight a (k i) * phase (u i) (k i)))
      (kernel a u) := by
  unfold kernel
  rw [(product_sum (fun i => shifted a (u i)) (fun i => shifted_summable ha (u i))).tsum_eq]
  simp_rw [one_dim ha]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (product_sum (fun i k => weight a k * phase (u i) k)
    (fun i => dual_summable ha (u i))).mul_left _

#print axioms product_sum
#print axioms shifted_summable
#print axioms transform
end Quantitative.Jacobi
