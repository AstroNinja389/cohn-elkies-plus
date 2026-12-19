import StrongFourPoint

/-! The local bound in §4 with the original masses, including the case
where one of the shells contains no centers. -/
noncomputable section
open Real Finset GaussianAmplification
namespace Quantitative.FourPoint

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def localSum (X : ι → V) (Y : κ → V) (f : ι → ℝ) (g : κ → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (t : ℝ) : ℂ :=
  ∑ i, ∑ j, ((f i : ℂ) * (g j : ℂ)) * phase (a i + b j - fourierPair t (X i) (Y j))

def mass (f : ι → ℝ) := ∑ i, f i

structure GroupBound (X : ι → V) (f : ι → ℝ) (u t B : ℝ) where
  L : ℝ
  A : ℝ
  W : ℝ
  pos : 0 < L
  nonneg : 0 ≤ W
  lower : ∀ i, L ≤ f i
  upper : ∀ i, f i ≤ A
  J : ℕ
  K : ℕ
  j : Diff ι → Fin J
  k : Diff ι × Diff ι → Fin K
  count : ClassBound j k (difference X) u (GaussianCS.width u t) (Fintype.card ι * W)
  bound : (J : ℝ)^2 * K * A^4 * W / L ≤ B

variable {X : ι → V} {Y : κ → V} {f : ι → ℝ} {g : κ → ℝ} {u t B C : ℝ}

namespace GroupBound
variable (h : GroupBound X f u t B)
include h

omit [InnerProductSpace ℝ V] in
theorem mass_nn : 0 ≤ mass f := sum_nonneg fun i _ => h.pos.le.trans (h.lower i)

omit [InnerProductSpace ℝ V] in
theorem bound_nn : 0 ≤ B := by
  have := h.pos
  have := h.nonneg
  exact le_trans (by positivity) h.bound

omit [InnerProductSpace ℝ V] in
theorem normalize (hm : 0 < mass f) : ∃ p : Law ι, ∀ i, mass f * p.w i = f i := by
  let p : Law ι := {
    w := fun i => f i / mass f
    nonneg := fun i => div_nonneg (h.pos.le.trans (h.lower i)) hm.le
    total := by rw [← sum_div]; exact div_self hm.ne' }
  exact ⟨p, fun i => mul_div_cancel₀ _ hm.ne'⟩

variable [FiniteDimensional ℝ V]

theorem bound_quad (hu : 0 < u) (ht : 0 < t) (hm : 0 < mass f)
    (p : Law ι) (he : ∀ i, mass f * p.w i = f i) :
    mass f ^ 8 * quad X p u t ≤ mass f ^ 5 * B := by
  have hh := weighted_quad X p h.j h.k hu ht hm h.pos h.nonneg
    (A := h.A) (fun i => (he i).le.trans (h.upper i))
    (fun i => (h.lower i).trans (he i).ge) h.count
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.bound (by positivity))
end GroupBound

variable [FiniteDimensional ℝ V]

theorem local_bound (hu : 0 < u) (ht : 0 < t) (h : GroupBound X f u t B)
    (h' : GroupBound Y g u t C) (a : ι → ℝ) (b : κ → ℝ) :
    ‖localSum X Y f g a b t‖ ^ 8 ≤
      (GaussianCS.width u t / t) ^ Module.finrank ℝ V *
      (mass f ^ 5 * B) * (mass g ^ 5 * C) := by
  have hf := h.mass_nn
  have hg := h'.mass_nn
  have hB := h.bound_nn
  have hC := h'.bound_nn
  have hQ : 0 < GaussianCS.width u t := by unfold GaussianCS.width; positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [localSum, mass]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [localSum, mass]
  have mf : 0 < mass f := sum_pos (fun i _ => h.pos.trans_le (h.lower i)) univ_nonempty
  have mg : 0 < mass g := sum_pos (fun i _ => h'.pos.trans_le (h'.lower i)) univ_nonempty
  obtain ⟨p,hp⟩ := h.normalize mf
  obtain ⟨q,hq⟩ := h'.normalize mg
  have he : localSum X Y f g a b t =
      (mass f : ℂ) * (mass g : ℂ) * corr p q X Y a b t := by
    simp only [localSum, corr, mean, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hp i, ← hq j, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos mf, abs_of_pos mg, mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (four_point p q X Y a b hu ht)
    (by positivity : 0 ≤ mass f ^ 8 * mass g ^ 8)).trans ?_
  have h1 := h.bound_quad hu ht mf p hp
  have h2 := h'.bound_quad hu ht mg q hq
  have h3 := mul_le_mul h1 h2 (mul_nonneg (by positivity) (quad_nonneg _ _ _ _))
    (by positivity)
  conv_rhs => rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity :
    0 ≤ (GaussianCS.width u t / t) ^ Module.finrank ℝ V))
  ring

#print axioms GroupBound.bound_quad
#print axioms local_bound
end Quantitative.FourPoint
