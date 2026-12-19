import StrongLocalization

/-! The two moments of the Gaussian mass follow from ordinary Gaussian
integration and the real theta sum for exactly the same finite set. -/
noncomputable section
open Real MeasureTheory GaussianFourier
namespace Quantitative.FourPoint

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι]

def total (X : ι → V) (a : ℝ) (s : V) := ∑ i, weight a (X i) s

theorem single_integral (x : V) {a : ℝ} (ha : 0 < a) :
    (∫ s, weight a x s) = (1 / (2*a)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
  unfold weight
  rw [← integral_add_right_eq_self (fun s : V => exp (-2 * π * a * ‖s-x‖^2)) x]
  simp only [add_sub_cancel_right, show (-2 : ℝ) * π * a = -(2 * π * a) by ring]
  rw [integral_rexp_neg_mul_sq_norm (show 0 < 2 * π * a by positivity)]
  congr 1
  field_simp

theorem first_moment (X : ι → V) {a : ℝ} (ha : 0 < a) :
    Integrable (total X a) ∧
    (∫ s, total X a s) =
      Fintype.card ι * (1 / (2*a)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
  have hi (i : ι) : Integrable (weight a (X i)) := by
    by_contra hn
    have he := single_integral (X i) ha
    rw [integral_undef hn] at he
    exact (ne_of_gt (by positivity)) he.symm
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  unfold total
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [single_integral _ ha]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [InnerProductSpace ℝ V] in
theorem total_square (X : ι → V) (a : ℝ) (s : V) :
    localized X a 0 s = ((total X a s ^ 2 : ℝ) : ℂ) := by
  unfold localized total
  rw [sq, Finset.sum_mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pair, kernel, weight, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem second_moment (X : ι → V) {a : ℝ} (ha : 0 < a) :
    Integrable (fun s => total X a s ^ 2) ∧
    (∫ s, total X a s ^ 2) =
      (1 / (4*a)) ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X a).re := by
  obtain ⟨hi,he⟩ := localization X (z := a) ha 0
  have hh : localized X a 0 = fun s => ((total X a s ^ 2 : ℝ) : ℂ) :=
    funext (total_square _ _)
  rw [hh] at hi he
  refine ⟨hi.re, ?_⟩
  have hf : factor (Module.finrank ℝ V) a =
      (((1 / (4*a)) ^ (Module.finrank ℝ V / 2 : ℝ) : ℝ) : ℂ) := by
    rw [factor, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [integral_complex_ofReal, Complex.ofReal_zero, mul_zero, sub_zero, hf] at he
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul] using congrArg Complex.re he


def scale (d : ℕ) (a : ℝ) := (2*a) ^ (d / 2 : ℝ)
def normalized (X : ι → V) (a : ℝ) (s : V) :=
  scale (Module.finrank ℝ V) a * total X a s

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem normalized_nonneg (X : ι → V) {a : ℝ} (ha : 0 < a) (s : V) :
    0 ≤ normalized X a s :=
  mul_nonneg (by unfold scale; positivity) (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

theorem normalized_first (X : ι → V) {a : ℝ} (ha : 0 < a) :
    (∫ s, normalized X a s) = (Fintype.card ι : ℝ) := by
  unfold normalized scale
  rw [integral_const_mul, (first_moment X ha).2, mul_left_comm,
    ← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity),
    Real.one_rpow, mul_one]

theorem normalized_second (X : ι → V) {a : ℝ} (ha : 0 < a) :
    (∫ s, normalized X a s ^ 2) =
      a ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X a).re := by
  unfold normalized scale
  simp_rw [mul_pow]
  rw [integral_const_mul, (second_moment X ha).2, ← mul_assoc, sq,
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  rw [show 2*a*(2*a)*(1/(4*a)) = a by field_simp; norm_num]

theorem gaussian_moments (X : ι → V) {a S : ℝ} (ha : 0 < a)
    (hN : (Fintype.card ι : ℝ) ≤ S)
    (hθ : a ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X a).re ≤ S) :
    Moments volume (normalized X a) S := by
  refine ⟨normalized_nonneg X ha, (first_moment X ha).1.const_mul _, ?_,
    (normalized_first X ha).le.trans hN, (normalized_second X ha).le.trans hθ⟩
  simp only [normalized, mul_pow]
  exact (second_moment X ha).1.const_mul _

#print axioms gaussian_moments
#print axioms first_moment
#print axioms second_moment
end Quantitative.FourPoint
