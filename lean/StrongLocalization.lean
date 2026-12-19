import StrongMoments

/-! Gaussian localization for a finite set of centers, before taking
periodic limits. The integral is over the entire Euclidean space.
No matching of opposite faces of a period cell is needed here. -/
noncomputable section
open Real MeasureTheory GaussianFourier
open scoped RealInnerProductSpace
namespace Quantitative.FourPoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def kernel (z : ℂ) (x y : V) := Complex.exp (-π * z * (‖x-y‖ : ℂ)^2)

def pair (z : ℂ) (t : ℝ) (x y s : V) :=
  kernel (2*z) s x * kernel (2*z) s y * kernel (-Complex.I * t) x y

theorem square_split (s x y : V) :
    ‖s-x‖^2 + ‖s-y‖^2 = 2 * ‖s - (1/2 : ℝ) • (x+y)‖^2 + ‖x-y‖^2 / 2 := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_add_sq_real,
    real_inner_smul_right, inner_add_right, mul_pow, sq_abs]
  ring

theorem pair_split (z : ℂ) (t : ℝ) (x y s : V) :
    pair z t x y s = Complex.exp (-(4 * π * z) *
      (‖s - (1/2 : ℝ) • (x+y)‖ : ℂ)^2) * kernel (z - Complex.I*t) x y := by
  have he := congrArg Complex.ofReal (square_split s x y)
  push_cast at he
  unfold pair kernel
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination -(2 * π * z) * he

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def factor (d : ℕ) (z : ℂ) := ((1 : ℂ) / (4*z)) ^ ((d : ℂ)/2)

theorem pair_integral {z : ℂ} (hz : 0 < z.re) (t : ℝ) (x y : V) :
    (∫ s, pair z t x y s) =
      factor (Module.finrank ℝ V) z * kernel (z - Complex.I*t) x y := by
  have hp : 0 < (4 * π * z).re := by simp; positivity
  simp_rw [pair_split]
  rw [integral_mul_const, ← integral_add_right_eq_self
    (fun s : V => Complex.exp (-(4 * π * z) * (‖s - (1/2 : ℝ) • (x+y)‖ : ℂ)^2))
    ((1/2 : ℝ) • (x+y))]
  simp only [add_sub_cancel_right]
  rw [integral_cexp_neg_mul_sq_norm hp, factor]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (π : ℂ) / (4 * π * z) = 1 / (4*z) by
    rw [mul_comm (4 : ℂ), mul_assoc]
    simpa using mul_div_mul_left (1 : ℂ) (4*z) hpi]

theorem pair_integrable {z : ℂ} (hz : 0 < z.re) (t : ℝ) (x y : V) :
    Integrable (pair z t x y) := by
  by_contra hn
  have he := pair_integral hz t x y
  rw [integral_undef hn] at he
  have hz' : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl
    (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hz')))) (Complex.exp_ne_zero _) he.symm

variable {ι : Type*} [Fintype ι]

def finiteTheta (X : ι → V) (z : ℂ) := ∑ i, ∑ j, kernel z (X i) (X j)
def localized (X : ι → V) (z : ℂ) (t : ℝ) (s : V) :=
  ∑ i, ∑ j, pair z t (X i) (X j) s

theorem localization (X : ι → V) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    Integrable (localized X z t) ∧
    (∫ s, localized X z t s) =
      factor (Module.finrank ℝ V) z * finiteTheta X (z - Complex.I*t) := by
  have hi (i : ι) := integrable_finsetSum Finset.univ
    (fun j _ => pair_integrable hz t (X i) (X j))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  unfold localized finiteTheta
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => pair_integrable hz t (X i) (X j)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pair_integral hz t _ _


def weight (a : ℝ) (x s : V) := exp (-2 * π * a * ‖s-x‖^2)
def angle (z : ℂ) (t : ℝ) (x s : V) := π * (t - 2*z.im) * ‖x-s‖^2

open GaussianAmplification

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pair_formula (z : ℂ) (t : ℝ) (x y s : V) :
    pair z t x y s = (((weight z.re x s : ℂ) * (weight z.re y s : ℂ))) *
      phase (angle z t x s + angle z t y s - fourierPair t (x-s) (y-s)) := by
  have he : ‖x-y‖^2 = ‖x-s‖^2 + ‖y-s‖^2 - 2*⟪x-s,y-s⟫ := by
    have he := norm_sub_sq_real (x-s) (y-s)
    rw [sub_sub_sub_cancel_right] at he
    linarith
  have he' := congrArg Complex.ofReal he
  push_cast at he'
  simp only [pair, weight, angle, kernel, phase, fourierPair, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, norm_sub_rev s x, norm_sub_rev s y, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  rw [he']
  conv_lhs => rw [← Complex.re_add_im z]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem localized_sum (X : ι → V) (z : ℂ) (t : ℝ) (s : V) :
    localized X z t s =
      localSum (fun i => X i - s) (fun i => X i - s)
        (fun i => weight z.re (X i) s) (fun i => weight z.re (X i) s)
        (fun i => angle z t (X i) s) (fun i => angle z t (X i) s) t := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    pair_formula z t _ _ s

#print axioms localized_sum
#print axioms pair_integral
#print axioms localization
end Quantitative.FourPoint
