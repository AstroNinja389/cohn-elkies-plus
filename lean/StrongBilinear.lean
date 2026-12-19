import Amplification
import GaussianCS

/-! The two samples in §4 can have different underlying spaces, weights and
radii. Squaring the Gaussian estimate avoids taking fractional powers of
the two energies. -/
noncomputable section
open Real MeasureTheory Finset GaussianCS
open scoped RealInnerProductSpace ComplexConjugate
namespace Quantitative.FourPoint

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cross (t : ℝ) (X : ι → V) (Y : κ → V) (μ : ι → ℝ) (ν : κ → ℝ) : ℂ :=
  ∑ i, ∑ j, ((μ i : ℂ) * (ν j : ℂ)) * phase t (X i) (Y j)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def combine (μ : ι → ℝ) (f : ι → H) := ∑ i, (μ i : ℂ) • f i

theorem pairing (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → H) (g : κ → H) :
    inner ℂ (combine μ f) (combine ν g) =
      ∑ i, ∑ j, ((μ i : ℂ) * (ν j : ℂ)) * inner ℂ (f i) (g j) := by
  unfold combine
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, Complex.conj_ofReal, inner_smul_right, mul_assoc]

omit [InnerProductSpace ℝ V] in
theorem norm_sq {A Q : ℝ} (X : ι → V) (μ : ι → ℝ) (f : ι → H)
    (h : ∀ i j, inner ℂ (f i) (f j) = ↑(A * exp (-π * Q * ‖X i - X j‖ ^ 2))) :
    ‖combine μ f‖ ^ 2 = A * energy Q X μ := by
  apply Complex.ofReal_injective
  have hh := pairing μ μ f f
  rw [inner_self_eq_norm_sq_to_K] at hh
  rw [Complex.ofReal_pow]
  refine hh.trans ?_
  simp only [h, energy, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem cross_inner {A u t : ℝ} (X : ι → V) (Y : κ → V)
    (μ : ι → ℝ) (ν : κ → ℝ) (f : ι → H) (g : κ → H)
    (h : ∀ i j, inner ℂ (f i) (g j) =
      ((A : ℂ) * ↑(exp (-π * u * ‖X i‖ ^ 2)) * ↑(exp (-π * u * ‖Y j‖ ^ 2))) *
        phase t (X i) (Y j)) :
    inner ℂ (combine (reweight u X μ) f) (combine (reweight u Y ν) g) =
      (A : ℂ) * cross t X Y μ ν := by
  rw [pairing]
  simp only [cross, reweight, Complex.ofReal_mul, Finset.mul_sum, h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he (z : V) : (↑(exp (π*u*‖z‖^2)) : ℂ) * ↑(exp (-π*u*‖z‖^2)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show π*u*‖z‖^2 + -π*u*‖z‖^2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  conv_rhs => rw [← one_mul ((A : ℂ) * _), ← he (X i), ← one_mul (_ * _), ← he (Y j)]
  ring
end

/- These specializations of feature_inner and the scalar choice of p,q
are the same as in GaussianCS. They are private there. -/
section
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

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

lemma modulate_gram {q : ℝ} (hq : 0 < q) (x y : V) :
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

end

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


variable [FiniteDimensional ℝ V]

theorem cross_sq {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (X : ι → V) (Y : κ → V) (μ : ι → ℝ) (ν : κ → ℝ) :
    ‖cross t X Y μ ν‖ ^ 2 ≤ (width u t / t) ^ Module.finrank ℝ V *
      energy (width u t) X (reweight u X μ) * energy (width u t) Y (reweight u Y ν) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨p, q, a, hp, hq, heu, het, hea, hleft, hright, he⟩ := parameters hu ht
  let n : ℝ := Module.finrank ℝ V / 2
  let f := fun i => feature hp (a • X i) (0 : V)
  let g := fun j => feature hq (0 : V) (Y j)
  let μ' := reweight u X μ
  let ν' := reweight u Y ν
  have hF : ‖combine μ' f‖^2 = (1/(2*p))^n * energy (width u t) X μ' := by
    apply norm_sq
    intro i j
    rw [← hleft]
    exact translate_gram hp a _ _
  have hG : ‖combine ν' g‖^2 = (1/(2*q))^n * energy (width u t) Y ν' := by
    apply norm_sq
    intro i j
    rw [← hright]
    exact modulate_gram hq _ _
  have hFG : inner ℂ (combine μ' f) (combine ν' g) = (↑(u ^ n) : ℂ) * cross t X Y μ ν :=
    cross_inner X Y μ ν f g (fun i j => mixed_gram hp hq heu het hea _ _)
  have hc := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (combine μ' f) (combine ν' g)) 2
  rw [hFG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    mul_pow, mul_pow, hF, hG, mul_mul_mul_comm ((1/(2*p))^n),
    combine_factors hu ht hp hq he, mul_pow] at hc
  have hQ : 0 < width u t := by unfold width; positivity
  have hdim : ((width u t / t) ^ n) ^ 2 = (width u t / t) ^ Module.finrank ℝ V := by
    rw [← Real.rpow_mul_natCast (by positivity), show n * ((2 : ℕ) : ℝ) =
      (Module.finrank ℝ V : ℝ) by unfold n; push_cast; ring, Real.rpow_natCast]
  rw [hdim] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (u ^ n)^2 by positivity)
  exact hc.trans_eq (by simp only [μ', ν', mul_assoc])

#print axioms cross_sq
end Quantitative.FourPoint
