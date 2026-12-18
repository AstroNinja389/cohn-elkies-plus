import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators

open Finset
open scoped ComplexConjugate

noncomputable section

namespace GaussianAmplification

variable {α β : Type*} [Fintype α] [Fintype β]

/-!
Section III, equation (4). A signed tuple consists of m ordered pairs of samples.
Each first component has sign + and each second component has sign −. The proof
works for arbitrary finite distributions and any complex matrix. The even power
mean inequality applied twice includes the two Cauchy–Schwarz steps when m = 1.
-/

/-- The finite distribution of one sample. -/
structure Law (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

/-- A tuple with m positive and m negative samples. -/
abbrev Tuple (m : ℕ) (α : Type*) := Fin m → α × α

/-- The 2m-fold independent product law. -/
def Law.pairs (p : Law α) (m : ℕ) : Law (Tuple m α) where
  w X := ∏ i, p.w (X i).1 * p.w (X i).2
  nonneg X := prod_nonneg fun i _ => mul_nonneg (p.nonneg _) (p.nonneg _)
  total := by
    rw [← Fintype.sum_pow (fun z : α × α => p.w z.1 * p.w z.2) m,
        Fintype.sum_prod_type, ← sum_mul_sum, p.total, one_mul, one_pow]

/-- Complex expectation under a finite law. -/
def mean (p : Law α) (f : α → ℂ) := ∑ x, (p.w x : ℂ) * f x

/-- Product of positive phases times conjugates of negative phases. -/
def signedProd {m : ℕ} (f : α → ℂ) (X : Tuple m α) :=
  ∏ i, f (X i).1 * conj (f (X i).2)

omit [Fintype α] in
theorem signedProd_mul {m : ℕ} (f g : α → ℂ) (X : Tuple m α) :
    signedProd (fun x => f x * g x) X = signedProd f X * signedProd g X := by
  unfold signedProd
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [map_mul, mul_mul_mul_comm]

omit [Fintype α] in
theorem norm_signedProd {m : ℕ} {f : α → ℂ} (h : ∀ x, ‖f x‖ = 1) (X : Tuple m α) :
    ‖signedProd f X‖ = 1 := by
  simp [signedProd, norm_prod, h]

/-- Taking an even moment amounts to independently sampling signed pairs. -/
theorem mean_signedProd (p : Law α) (f : α → ℂ) (m : ℕ) :
    mean (p.pairs m) (signedProd f) = ((‖mean p f‖ ^ (2*m) : ℝ) : ℂ) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj]
  have hpair : (∑ z : α × α, (((p.w z.1 * p.w z.2 : ℝ) : ℂ) *
      (f z.1 * conj (f z.2)))) = mean p f * conj (mean p f) := by
    unfold mean
    rw [Fintype.sum_prod_type, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul, map_mul, Complex.conj_ofReal, mul_mul_mul_comm]
  rw [← hpair, Fintype.sum_pow]
  unfold mean
  refine sum_congr rfl fun X _ => ?_
  simp only [Law.pairs, signedProd, Complex.ofReal_mul, Complex.ofReal_prod, prod_mul_distrib]

theorem mean_swap (p : Law α) (q : Law β) (f : α → β → ℂ) :
    mean p (fun x => mean q (f x)) = mean q (fun y => mean p (fun x => f x y)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact mul_left_comm _ _ _

theorem mean_mul_left (p : Law α) (c : ℂ) (f : α → ℂ) :
    mean p (fun x => c * f x) = c * mean p f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Drop a unit-modulus multiplier by the triangle inequality and Jensen. -/
theorem jensen (p : Law α) (a f : α → ℂ) (ha : ∀ x, ‖a x‖ = 1) (n : ℕ) :
    ‖mean p (fun x => a x * f x)‖ ^ n ≤
      ‖mean p (fun x => ((‖f x‖ ^ n : ℝ) : ℂ))‖ := by
  have h : ‖mean p (fun x => a x * f x)‖ ≤ ∑ x, p.w x * ‖f x‖ := by
    unfold mean
    refine (norm_sum_le _ _).trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg x),
      norm_mul, ha, one_mul]
  calc
    _ ≤ (∑ x, p.w x * ‖f x‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) h n
    _ ≤ ∑ x, p.w x * ‖f x‖ ^ n :=
      Real.pow_arith_mean_le_arith_mean_pow univ p.w (fun x => ‖f x‖)
        (fun x _ => p.nonneg x) p.total (fun _ _ => norm_nonneg _) n
    _ ≤ _ := by
      unfold mean
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_eq_abs]
      exact le_abs_self _

/-- One application of weighted Jensen introduces all signed samples on one side. -/
theorem amplify_once (p : Law α) (q : Law β) (a : α → ℂ) (ha : ∀ x, ‖a x‖ = 1)
    (M : α → β → ℂ) (m : ℕ) :
    ‖mean p (fun x => a x * mean q (M x))‖ ^ (2*m) ≤
      ‖mean (q.pairs m) (fun Y => mean p (fun x => signedProd (M x) Y))‖ := by
  refine (jensen p a (fun x => mean q (M x)) ha (2*m)).trans_eq ?_
  simp_rw [← mean_signedProd]
  rw [mean_swap]

/-- The matrix of phases for two independent signed tuples. -/
def amplified {m : ℕ} (M : α → β → ℂ) (X : Tuple m α) (Y : Tuple m β) :=
  signedProd (fun x => signedProd (M x) Y) X

/-- Equation (4) in finite matrix form, with k = 2m. Unit-modulus row and column
factors are removed, and the original norm is raised to the power k². -/
theorem amplification (p : Law α) (q : Law β)
    (a : α → ℂ) (b : β → ℂ) (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1)
    (M : α → β → ℂ) (m : ℕ) :
    ‖mean p (fun x => a x * mean q (fun y => b y * M x y))‖ ^ ((2*m)^2) ≤
      ‖mean (p.pairs m) (fun X => mean (q.pairs m) (amplified M X))‖ := by
  have h₁ := amplify_once p q a ha (fun x y => b y * M x y) m
  simp_rw [signedProd_mul, mean_mul_left] at h₁
  have h₂ := amplify_once (q.pairs m) p (signedProd b) (norm_signedProd hb)
    (fun Y x => signedProd (M x) Y) m
  rw [pow_two (2*m), pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h₁ _).trans h₂

section Pairing

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Real phase in radians. -/
def phase (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

@[simp] theorem norm_phase (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Sum of the m differences in one tuple. -/
def signedSum {m : ℕ} (v : α → A) (X : Tuple m α) :=
  ∑ i, (v (X i).1 - v (X i).2)

omit [Fintype α] in
theorem signedProd_phase {m : ℕ} (φ : A →+ ℝ) (v : α → A) (X : Tuple m α) :
    signedProd (fun x => phase (φ (v x))) X = phase (φ (signedSum v X)) := by
  unfold signedProd signedSum phase
  rw [map_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [map_sub, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

omit [Fintype α] [Fintype β] in
theorem amplified_phase {m : ℕ} (φ : A →+ B →+ ℝ) (v : α → A) (w : β → B)
    (X : Tuple m α) (Y : Tuple m β) :
    amplified (fun x y => phase (φ (v x) (w y))) X Y =
      phase (φ (signedSum v X) (signedSum w Y)) := by
  unfold amplified
  simp_rw [signedProd_phase]
  exact signedProd_phase (φ.flip (signedSum w Y)) v X

theorem conj_mean (p : Law α) (f : α → ℂ) :
    conj (mean p f) = mean p (fun x => conj (f x)) := by
  simp only [mean, map_sum, map_mul, Complex.conj_ofReal]

theorem conj_phase_sub (a b c : ℝ) :
    conj (phase (a + b - c)) = phase (-a) * (phase (-b) * phase c) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_neg]
  congr 1
  ring

/-- The phase version of equation (4). Take φ(u,v) = 2πt ⟪u,v⟫ and take a and b
to be the respective squared norms times πt. Conjugating the original sum makes
the sign on the amplified pairing positive. -/
theorem amplification_phase (p : Law α) (q : Law β)
    (a : α → ℝ) (b : β → ℝ) (φ : A →+ B →+ ℝ)
    (v : α → A) (w : β → B) (m : ℕ) :
    ‖mean p (fun x => mean q (fun y => phase (a x + b y - φ (v x) (w y))))‖ ^ ((2*m)^2) ≤
      ‖mean (p.pairs m) (fun X => mean (q.pairs m) (fun Y =>
        phase (φ (signedSum v X) (signedSum w Y))))‖ := by
  have h := amplification p q (fun x => phase (-a x)) (fun y => phase (-b y))
    (fun x => norm_phase _) (fun y => norm_phase _)
    (fun x y => phase (φ (v x) (w y))) m
  rw [← Complex.norm_conj]
  simp_rw [conj_mean, conj_phase_sub, mean_mul_left]
  simpa only [show (fun X : Tuple m α => amplified (fun x y => phase (φ (v x) (w y))) X) =
      (fun X Y => phase (φ (signedSum v X) (signedSum w Y))) from
      funext (fun X => funext (amplified_phase φ v w X))] using h

end Pairing

section Restriction

/-- Total probability of samples excluded by the retention criterion. -/
def lost (p : Law α) (keep : α → Prop) [DecidablePred keep] :=
  ∑ x, if keep x then 0 else p.w x

theorem norm_mean_le_one (p : Law α) (f : α → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖mean p f‖ ≤ 1 := by
  unfold mean
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans_eq p.total)
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg x)]
  exact mul_le_of_le_one_right (p.nonneg x) (h x)

theorem restrict_mean (p : Law α) (keep : α → Prop) [DecidablePred keep]
    (f : α → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖mean p f‖ ≤ ‖mean p (fun x => if keep x then f x else 0)‖ + lost p keep := by
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
  unfold mean lost
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  by_cases hx : keep x
  · simp [hx]
  · simp only [hx, ite_false, mul_zero, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (p.nonneg x)]
    exact mul_le_of_le_one_right (p.nonneg x) (h x)

theorem mean_if (p : Law α) (P : Prop) [Decidable P] (f : α → ℂ) :
    (if P then mean p f else 0) = mean p (fun x => if P then f x else 0) := by
  by_cases h : P <;> simp [mean, h]

/-- Dropping exceptional samples on either side costs at most the sum of the
discarded probabilities. The retained weights are left unchanged. -/
theorem restrict_both (p : Law α) (q : Law β)
    (s : α → Prop) (r : β → Prop) [DecidablePred s] [DecidablePred r]
    (f : α → β → ℂ) (h : ∀ x y, ‖f x y‖ ≤ 1) :
    ‖mean p (fun x => mean q (f x))‖ ≤
      ‖mean p (fun x => mean q (fun y => if s x ∧ r y then f x y else 0))‖ +
        (lost p s + lost q r) := by
  rw [mean_swap, ← add_assoc]
  have h₁ := restrict_mean q r (fun y => mean p (fun x => f x y))
    (fun y => norm_mean_le_one p _ (fun x => h x y))
  simp_rw [mean_if] at h₁
  rw [mean_swap q p (fun y x => if r y then f x y else 0)] at h₁
  refine h₁.trans (add_le_add ?_ le_rfl)
  have h₂ := restrict_mean p s (fun x => mean q (fun y => if r y then f x y else 0))
    (fun x => norm_mean_le_one q _ (fun y => by
      by_cases hy : r y <;> simp [hy, h x y]))
  simpa only [mean_if, ite_and] using h₂

end Restriction

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real pairing in the Fourier phase. -/
def fourierPair (t : ℝ) : E →+ E →+ ℝ where
  toFun u := {
    toFun := fun v => 2 * Real.pi * t * inner ℝ u v
    map_zero' := by simp
    map_add' := by intro v w; rw [inner_add_right, mul_add] }
  map_zero' := by ext v; simp
  map_add' := by intro x y; ext v; simp [inner_add_left, mul_add]

/-- Equation (4) for finite samples in any real inner product space. -/
theorem amplification_distance (p : Law α) (q : Law β)
    (v : α → E) (w : β → E) (t : ℝ) (m : ℕ) :
    ‖mean p (fun x => mean q (fun y =>
      phase (Real.pi * t * ‖v x - w y‖ ^ 2)))‖ ^ ((2*m)^2) ≤
      ‖mean (p.pairs m) (fun X => mean (q.pairs m) (fun Y =>
        phase (2 * Real.pi * t * inner ℝ (signedSum v X) (signedSum w Y))))‖ := by
  have hd (x y : E) :
      Real.pi * t * ‖x - y‖ ^ 2 =
        Real.pi * t * ‖x‖ ^ 2 + Real.pi * t * ‖y‖ ^ 2 - fourierPair t x y := by
    rw [norm_sub_sq_real]
    simp only [fourierPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  simp_rw [hd]
  exact amplification_phase p q (fun x => Real.pi * t * ‖v x‖ ^ 2)
    (fun y => Real.pi * t * ‖w y‖ ^ 2) (fourierPair t) v w m

/-- Finite version of (4) with arbitrary restrictions on the two tuple laws. -/
theorem amplification_restricted (p : Law α) (q : Law β)
    (v : α → E) (w : β → E) (t : ℝ) (m : ℕ)
    (s : Tuple m α → Prop) (r : Tuple m β → Prop) [DecidablePred s] [DecidablePred r] :
    ‖mean p (fun x => mean q (fun y =>
      phase (Real.pi * t * ‖v x - w y‖ ^ 2)))‖ ^ ((2*m)^2) -
        (lost (p.pairs m) s + lost (q.pairs m) r) ≤
      ‖mean (p.pairs m) (fun X => mean (q.pairs m) (fun Y =>
        if s X ∧ r Y then phase (2 * Real.pi * t * inner ℝ (signedSum v X) (signedSum w Y))
        else 0))‖ := by
  rw [sub_le_iff_le_add]
  refine (amplification_distance p q v w t m).trans ?_
  exact restrict_both (p.pairs m) (q.pairs m) s r
    (fun X Y => phase (2 * Real.pi * t * inner ℝ (signedSum v X) (signedSum w Y)))
    (fun _ _ => (norm_phase _).le)

end Euclidean

#print axioms amplification
#print axioms amplification_phase
#print axioms amplification_distance
#print axioms amplification_restricted

end GaussianAmplification
