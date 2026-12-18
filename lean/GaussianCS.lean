import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# From a phase average to Gaussian energy

Section 2, “From phases to sums”. All sums are finite, with arbitrary nonnegative
weights. The two Gaussian families live in complex L² of the original Euclidean
space. The pairings are evaluated using Mathlib's Gaussian Fourier integral.
-/

noncomputable section

open MeasureTheory Real GaussianFourier Finset
open scoped RealInnerProductSpace ComplexConjugate

namespace GaussianCS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Fourier phase with the positive sign convention. -/
def phase (t : ℝ) (x y : V) : ℂ :=
  Complex.exp (↑(2 * π * t * ⟪x, y⟫) * Complex.I)

/-- A Gaussian translated by x and modulated at frequency v. -/
def packet (b : ℝ) (x v ξ : V) : ℂ :=
  ↑(exp (-π * b * ‖ξ - x‖ ^ 2)) * phase 1 v ξ

private lemma packet_norm (b : ℝ) (x v ξ : V) :
    ‖packet b x v ξ‖ ^ 2 = exp (-(2 * π * b) * ‖ξ - x‖ ^ 2) := by
  simp [packet, phase, Complex.norm_exp, sq, ← Real.exp_add]
  ring

private lemma complete_square {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x y ξ : V) :
    b * ‖ξ + ((b / (b+c)) • x + (c / (b+c)) • y) - x‖ ^ 2 +
    c * ‖ξ + ((b / (b+c)) • x + (c / (b+c)) • y) - y‖ ^ 2 =
    (b+c) * ‖ξ‖ ^ 2 + (b*c / (b+c)) * ‖x-y‖ ^ 2 := by
  have hbc : 0 < b+c := by positivity
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm y x]
  field_simp
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma packet_memLp {b : ℝ} (hb : 0 < b) (x v : V) :
    MemLp (packet b x v) 2 volume := by
  have h : Continuous (packet b x v) := by unfold packet phase; fun_prop
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simp_rw [packet_norm]
  suffices Integrable (fun ξ : V => exp (-(2 * π * b) * ‖ξ‖ ^ 2)) by
    exact this.comp_sub_right x
  by_contra he
  have hi := integral_rexp_neg_mul_sq_norm (V := V) (show 0 < 2 * π * b by positivity)
  rw [integral_undef he] at hi
  exact (ne_of_gt (by positivity)) hi.symm

/-- A square-integrable representative of the Gaussian packet. -/
def feature {b : ℝ} (hb : 0 < b) (x v : V) : Lp ℂ 2 (volume : Measure V) :=
  (packet_memLp hb x v).toLp _

private lemma centered_integral {b : ℝ} (hb : 0 < b) (w : V) :
    (∫ ξ : V, (↑(exp (-π * b * ‖ξ‖ ^ 2)) : ℂ) * phase 1 w ξ) =
      ↑((1 / b) ^ (Module.finrank ℝ V / 2 : ℝ) * exp (-π * (1 / b) * ‖w‖ ^ 2)) := by
  have hp : 0 < ((↑(π * b)) : ℂ).re := by simp; positivity
  rw [← show (π / (π * b) : ℝ) = 1 / b by field_simp, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  convert integral_cexp_neg_mul_sq_norm_add hp (2 * π * Complex.I) w using 2
  · funext ξ
    rw [phase, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · push_cast
    rfl
  · congr 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma packet_product {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (x y v w ξ : V) :
    let z := (b / (b+c)) • x + (c / (b+c)) • y
    inner ℂ (packet b x v (ξ+z)) (packet c y w (ξ+z)) =
      (↑(exp (-π * (b*c / (b+c)) * ‖x-y‖ ^ 2)) * phase 1 (w-v) z) *
      (↑(exp (-π * (b+c) * ‖ξ‖ ^ 2)) * phase 1 (w-v) ξ) := by
  dsimp only
  rw [RCLike.inner_apply]
  simp only [packet, phase, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [inner_sub_left, inner_add_right]
  have hs := congrArg Complex.ofReal (complete_square hb hc x y ξ)
  push_cast at hs ⊢
  linear_combination - (π : ℂ) * hs

/-- The pairing of two translated, modulated Gaussian packets. -/
theorem feature_inner {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x y v w : V) :
    inner ℂ (feature hb x v) (feature hc y w) =
      (↑(exp (-π * (b*c / (b+c)) * ‖x-y‖ ^ 2)) *
        phase 1 (w-v) ((b / (b+c)) • x + (c / (b+c)) • y)) *
      ↑((1 / (b+c)) ^ (Module.finrank ℝ V / 2 : ℝ) *
        exp (-π * (1 / (b+c)) * ‖w-v‖ ^ 2)) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ ξ, inner ℂ (packet b x v ξ) (packet c y w ξ) := by
      apply integral_congr_ae
      filter_upwards [(packet_memLp hb x v).coeFn_toLp,
        (packet_memLp hc y w).coeFn_toLp] with ξ h₁ h₂
      unfold feature
      rw [h₁, h₂]
    _ = _ := by
      rw [← integral_add_right_eq_self (fun ξ => inner ℂ (packet b x v ξ) (packet c y w ξ))
        ((b / (b+c)) • x + (c / (b+c)) • y)]
      simp_rw [packet_product hb hc]
      rw [integral_const_mul, centered_integral (add_pos hb hc)]

#print axioms feature_inner

private lemma translate_gram {p : ℝ} (hp : 0 < p) (a : ℝ) (x y : V) :
    inner ℂ (feature hp (a • x) 0) (feature hp (a • y) 0) =
      ↑((1 / (2*p)) ^ (Module.finrank ℝ V / 2 : ℝ) *
        exp (-π * (p*a^2 / 2) * ‖x-y‖ ^ 2)) := by
  rw [feature_inner, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← two_mul, show p*p/(2*p) = p/2 by field_simp]
  simp only [phase, sub_self, inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), exp_zero,
    Complex.ofReal_mul]
  rw [show -π * (p / 2) * (a^2 * ‖x-y‖^2) = -π * (p*a^2 / 2) * ‖x-y‖^2 by ring,
    mul_comm]

private lemma modulate_gram {q : ℝ} (hq : 0 < q) (x y : V) :
    inner ℂ (feature hq 0 x) (feature hq 0 y) =
      ↑((1 / (2*q)) ^ (Module.finrank ℝ V / 2 : ℝ) *
        exp (-π * (1 / (2*q)) * ‖x-y‖ ^ 2)) := by
  rw [feature_inner, ← two_mul, norm_sub_rev x y]
  simp [phase]

private lemma mixed_gram {p q a t u : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : 1 / (p+q) = u) (ht : p / (p+q) * a = t)
    (ha : p*q / (p+q) * a^2 = u) (x y : V) :
    inner ℂ (feature hp (a • x) 0) (feature hq 0 y) =
      (↑(u ^ (Module.finrank ℝ V / 2 : ℝ)) *
        ↑(exp (-π * u * ‖x‖ ^ 2)) * ↑(exp (-π * u * ‖y‖ ^ 2))) * phase t x y := by
  rw [feature_inner, hu, sub_zero, sub_zero, smul_zero, add_zero, smul_smul, ht,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show -π * (p*q/(p+q)) * (a^2 * ‖x‖^2) = -π * u * ‖x‖^2 by rw [← ha]; ring,
    phase, phase, real_inner_smul_right, real_inner_comm x y,
    show 2 * π * 1 * (t * ⟪x, y⟫) = 2 * π * t * ⟪x, y⟫ by ring]
  simp only [Complex.ofReal_mul]
  ring

variable {ι : Type*} [Fintype ι]

/-- Gaussian energy of a finite weighted family, including diagonal pairs. -/
def energy (Q : ℝ) (X : ι → V) (μ : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, μ i * μ j * exp (-π * Q * ‖X i - X j‖ ^ 2)

/-- Phase sum of two independent draws from the same finite law. -/
def phaseSum (t : ℝ) (X : ι → V) (μ : ι → ℝ) : ℂ :=
  ∑ i, ∑ j, ((μ i : ℂ) * (μ j : ℂ)) * phase t (X i) (X j)

/-- Undo the real Gaussian weights in the mixed pairing. -/
def reweight (u : ℝ) (X : ι → V) (μ : ι → ℝ) (i : ι) : ℝ :=
  μ i * exp (π * u * ‖X i‖ ^ 2)

section FiniteSums

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def mix (μ : ι → ℝ) (f : ι → H) := ∑ i, (μ i : ℂ) • f i

private theorem mix_inner (μ : ι → ℝ) (f g : ι → H) :
    inner ℂ (mix μ f) (mix μ g) =
      ∑ i, ∑ j, ((μ i : ℂ) * (μ j : ℂ)) * inner ℂ (f i) (g j) := by
  unfold mix
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, Complex.conj_ofReal, inner_smul_right, mul_assoc]

omit [InnerProductSpace ℝ V] in
private theorem mix_norm {A Q : ℝ} (X : ι → V) (μ : ι → ℝ) (f : ι → H)
    (h : ∀ i j, inner ℂ (f i) (f j) = ↑(A * exp (-π * Q * ‖X i - X j‖ ^ 2))) :
    ‖mix μ f‖ ^ 2 = A * energy Q X μ := by
  apply Complex.ofReal_injective
  have hh := mix_inner μ f f
  rw [inner_self_eq_norm_sq_to_K] at hh
  rw [Complex.ofReal_pow]
  refine hh.trans ?_
  simp only [h, energy, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem mix_cross {A u t : ℝ} (X : ι → V) (μ : ι → ℝ) (f g : ι → H)
    (h : ∀ i j, inner ℂ (f i) (g j) =
      ((A : ℂ) * ↑(exp (-π * u * ‖X i‖ ^ 2)) * ↑(exp (-π * u * ‖X j‖ ^ 2))) *
        phase t (X i) (X j)) :
    inner ℂ (mix (reweight u X μ) f) (mix (reweight u X μ) g) =
      (A : ℂ) * phaseSum t X μ := by
  rw [mix_inner]
  simp only [phaseSum, reweight, Complex.ofReal_mul, Finset.mul_sum, h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he (k : ι) : (↑(exp (π*u*‖X k‖^2)) : ℂ) * ↑(exp (-π*u*‖X k‖^2)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show π*u*‖X k‖^2 + -π*u*‖X k‖^2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  conv_rhs => rw [← one_mul ((A : ℂ) * _), ← he i, ← one_mul (_ * _), ← he j]
  ring

end FiniteSums

/-- The coefficient Q of the squared distance in the energy bound. -/
def width (u t : ℝ) := (t^2 + u^2) / (2*u)

private theorem parameters {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    ∃ p q a : ℝ, 0 < p ∧ 0 < q ∧ 1 / (p+q) = u ∧ p / (p+q) * a = t ∧
      p*q / (p+q) * a^2 = u ∧ p*a^2 / 2 = width u t ∧ 1 / (2*q) = width u t ∧
      (1 / (2*p)) * (1 / (2*q)) = (u * (width u t / t)) ^ 2 := by
  let p := t^2 / (u * (t^2 + u^2))
  let q := u / (t^2 + u^2)
  let a := (t^2 + u^2) / t
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have he : p + q = 1 / u := by
    unfold p q
    field_simp
  refine ⟨p, q, a, hp, hq, ?_⟩
  rw [he]
  unfold p q a width
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

private lemma combine_factors {u t p q : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (he : (1 / (2*p)) * (1 / (2*q)) = (u * (width u t / t)) ^ 2)
    (n : ℝ) :
    (1 / (2*p)) ^ n * (1 / (2*q)) ^ n =
      (u ^ n * (width u t / t) ^ n) ^ 2 := by
  have hQ : 0 < width u t := by unfold width; positivity
  rw [← Real.mul_rpow (by positivity) (by positivity), he, sq,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hu.le (by positivity), sq]

omit [MeasurableSpace V] [BorelSpace V]

/-- The exact estimate before using a bound on the radii. The law need not be normalized. -/
theorem phase_le_energy {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (X : ι → V) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ‖phaseSum t X μ‖ ≤ (width u t / t) ^ (Module.finrank ℝ V / 2 : ℝ) *
      energy (width u t) X (reweight u X μ) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨p, q, a, hp, hq, heu, het, hea, hleft, hright, he⟩ := parameters hu ht
  let halfDim : ℝ := Module.finrank ℝ V / 2
  let f := fun i => feature hp (a • X i) (0 : V)
  let g := fun i => feature hq (0 : V) (X i)
  let ν := reweight u X μ
  have hF : ‖mix ν f‖^2 = (1/(2*p))^halfDim * energy (width u t) X ν := by
    apply mix_norm
    intro i j
    rw [← hleft]
    exact translate_gram hp a _ _
  have hG : ‖mix ν g‖^2 = (1/(2*q))^halfDim * energy (width u t) X ν := by
    apply mix_norm
    intro i j
    rw [← hright]
    exact modulate_gram hq _ _
  have hFG : inner ℂ (mix ν f) (mix ν g) = (↑(u ^ halfDim) : ℂ) * phaseSum t X μ :=
    mix_cross X μ f g (fun i j => mixed_gram hp hq heu het hea _ _)
  have hν (i : ι) : 0 ≤ ν i := mul_nonneg (hμ i) (exp_pos _).le
  have hE : 0 ≤ energy (width u t) X ν :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hν i) (hν j)) (exp_pos _).le
  have hQ : 0 < width u t := by unfold width; positivity
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (mix ν f) (mix ν g)
  rw [hFG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcs
  apply le_of_mul_le_mul_left _ (show 0 < u ^ halfDim by positivity)
  refine hcs.trans ?_
  apply le_of_sq_le_sq _ (by
    change 0 ≤ u ^ halfDim * ((width u t / t)^halfDim * energy (width u t) X ν)
    positivity)
  rw [mul_pow, hF, hG, mul_mul_mul_comm, combine_factors hu ht hp hq he]
  exact le_of_eq (by dsimp only [ν, halfDim]; ring)

#print axioms phase_le_energy

/-- The finite shell estimate of §2. The additive error D is in squared radius.
For fixed u, an error of order o(n) gives only the multiplier exp(o(n)). -/
theorem phase_le_shell_energy {u t D : ℝ} (hu : 0 < u) (ht : 0 < t)
    (X : ι → V) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hX : ∀ i, ‖X i‖ ^ 2 ≤ Module.finrank ℝ V / (4 * π * u) + D) :
    ‖phaseSum t X μ‖ ≤
      (exp 1 * width u t / t) ^ (Module.finrank ℝ V / 2 : ℝ) *
        exp (2 * π * u * D) * energy (width u t) X μ := by
  let halfDim : ℝ := Module.finrank ℝ V / 2
  have hQ : 0 < width u t := by unfold width; positivity
  have hE : energy (width u t) X (reweight u X μ) ≤
      exp (halfDim + 2 * π * u * D) * energy (width u t) X μ := by
    simp only [energy, reweight, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h : π * u * ‖X i‖ ^ 2 + π * u * ‖X j‖ ^ 2 ≤ halfDim + 2 * π * u * D := by
      calc
        _ ≤ π*u * (Module.finrank ℝ V / (4*π*u) + D) +
            π*u * (Module.finrank ℝ V / (4*π*u) + D) := by gcongr <;> apply hX
        _ = _ := by unfold halfDim; field_simp; ring
    rw [mul_mul_mul_comm (μ i), ← Real.exp_add, ← mul_assoc (exp (halfDim + 2 * π * u * D)),
      mul_comm (exp (halfDim + 2 * π * u * D))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (mul_nonneg (hμ i) (hμ j)))
      (exp_pos _).le
  calc
    _ ≤ _ := phase_le_energy hu ht X μ hμ
    _ ≤ (width u t / t)^halfDim * (exp (halfDim + 2 * π * u * D) * energy (width u t) X μ) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by
      rw [mul_div_assoc, Real.mul_rpow (exp_pos _).le (by positivity), Real.exp_one_rpow,
        Real.exp_add]
      unfold halfDim
      ring

#print axioms phase_le_shell_energy

end GaussianCS
