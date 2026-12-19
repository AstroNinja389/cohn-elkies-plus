import StrongConditional
import StrongMean
import StrongSmoothing
import StrongTwoCodes

/-! Spherical input to the two-code estimate. The dimension is 2m+4.
The two-coordinate formula is stated with the equatorial normalizing
constant absorbed into the polynomial multiplier k. -/
noncomputable section
open Real Set MeasureTheory Submodule
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {m n : ℕ} {t : S → S → ℝ} {k a D γ : ℝ} {b : ℝ → ℝ}

def weight (t : S → S → ℝ) (m n : ℕ) (k : ℝ) (x y : S) :=
  k * trunc m n (t x y)

def zonal (t : S → S → ℝ) (b : ℝ → ℝ) (x y : S) := b (t x y)

structure SphereLaw (μ : Measure S) (t : S → S → ℝ) (m : ℕ) (k : ℝ) : Prop where
  pos : 0 ≤ k
  coords : Features t
  symm : ∀ x y, t x y = t y x
  unit : ∀ x, t x x = 1
  bound : ∀ x y, |t x y| ≤ 1
  orthogonal : ∀ y, ∃ x, t x y = 0
  swap : ∀ x y (f g : ℝ → ℝ), Continuous f → Continuous g →
    (∫ v, f (t x v) * g (t y v) ∂μ) = ∫ v, f (t y v) * g (t x v) ∂μ
  slice_eq : ∀ (n : ℕ) (b : ℝ → ℝ), Continuous b → ∀ x y,
    smooth μ (weight t m n k) (zonal t b) x y =
      average μ m n |t x y| (t x) (zonal t b x)

def FiniteGram (B : S → S → ℝ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (p : S → V),
    Continuous p ∧ span ℝ (Set.range p) = ⊤ ∧ ∀ x y, B x y = inner ℝ (p x) (p y)

structure Input (μ : Measure S) (t : S → S → ℝ) (b : ℝ → ℝ) (a γ D : ℝ) : Prop where
  positive : 0 < a
  strict : a < 1
  cont : Continuous b
  gram : FiniteGram (zonal t b)
  mean : ∀ x, ∫ y, b (t x y) ∂μ = 1
  bound : Bound t (zonal t b) a γ D

theorem SphereLaw.row (h : SphereLaw μ t m k) (n : ℕ) (y : S) :
    (∫ v, weight t m n k y v ∂μ) ≤ 1 := by
  obtain ⟨x,hx⟩ := h.orthogonal y
  have he := h.slice_eq n (fun _ => 1) continuous_const x y
  have hh := average_upper (μ := μ) m n (t := |t x y|)
    ⟨by linarith [abs_nonneg (t x y)],h.bound x y⟩ (h.coords.continuous x)
    (fun z => abs_le.mp (h.bound x z)) (f := fun _ => 1) continuous_const
    (fun _ => zero_le_one) (by simp)
  simp only [hx, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_pow, one_mul] at hh
  simpa only [he, hx, abs_zero, zonal, smooth, applyKernel, mul_one] using
    (show smooth μ (weight t m n k) (zonal t (fun _ => 1)) x y ≤ 1 from
      he.trans_le (by rw [hx,abs_zero]; exact hh))

theorem Input.shift_mean [Nonempty S] (h : SphereLaw μ t m k) (p : Input μ t b a γ D)
    (x : S) : γ ≤ ∫ y, (t x y - a) * b (t x y) ∂μ := by
  let f (z : ℝ) := (z-a-γ)*b z
  have hf : Continuous f :=
    ((continuous_id.sub continuous_const).sub continuous_const).mul p.cont
  have hd (z : S) : f (t z z) ≤ D := by
    have hu : b (t z z) ≤ D := p.bound.diag z
    have hn : 0 ≤ b (t z z) := p.bound.nn z z
    exact (mul_le_of_le_one_left hn
      (show t z z-a-γ ≤ 1 by rw [h.unit]; linarith [p.positive,p.bound.gap])).trans hu
  have hr (z : S) : (∫ y, f (t z y) ∂μ) = ∫ y, f (t x y) ∂μ := by
    simpa only [mul_one] using h.swap z x f (fun _ => 1) hf continuous_const
  have hh := PSD.row (B := fun z y => f (t z y)) p.bound.shift
    (fun z => hf.comp (h.coords.continuous z)) (fun z y => congrArg f (h.symm z y)) hd hr
  have h₁ : Integrable (fun y => (t x y-a)*b (t x y)) μ :=
    int_cont (((h.coords.continuous x).sub continuous_const).mul
      (p.cont.comp (h.coords.continuous x)))
  have h₂ : Integrable (fun y => γ*b (t x y)) μ :=
    (int_cont (p.cont.comp (h.coords.continuous x))).const_mul γ
  have he (z : ℝ) : f z = (z-a)*b z - γ*b z := by unfold f; ring
  simp_rw [he] at hh
  rw [integral_sub h₁ h₂, integral_const_mul, p.mean, mul_one] at hh
  exact sub_nonneg.mp hh

theorem Input.centered (p : Input μ t b a γ D) :
    PSD (fun x y => zonal t b x y - 1) := by
  obtain ⟨_,_,_,_,_,hp,_,hb⟩ := p.gram
  exact Code.centered (μ := μ) hp hb p.mean

end Quantitative.Code
#print axioms Quantitative.Code.SphereLaw.row
#print axioms Quantitative.Code.Input.shift_mean
#print axioms Quantitative.Code.Input.centered
