import StrongSmoothedCode

/-! Explicit mixed incidence estimates. The degree of the auxiliary
polynomial has disappeared from both estimates. -/
noncomputable section
open Real Set MeasureTheory Submodule
namespace Quantitative.Code

variable {S : Type} {m : ℕ} {t H B J : S → S → ℝ}
  {a b c D E γ δ ε σ η : ℝ}

theorem PSD.diag (h : PSD B) (x : S) : 0 ≤ B x x := by
  simpa [mass] using h.mass_nonneg (fun _ : Unit => x)

def factor (ε γ : ℝ) := 4/(ε*γ)
def threshold (m : ℕ) (c ε γ : ℝ) := ε*γ/4/(1-c^2)^m

def Smoothed.compare (p : Smoothed t B J m a γ ε)
    (hp : Bound t B a γ D) (ha : 0 < a) (ha' : a < 1) (he : 0 < ε)
    (hd : ∀ x, H x x ≤ D) (hu : ∀ x y, (1-|t x y|^2)^m * H x y ≤ 1) :
    Comparison t H a γ D (factor ε γ) where
  B := B
  J := J
  bound := hp
  positive := ha
  factor := by have := hp.gap; unfold factor; positivity
  nn := p.nn
  order := p.order
  diag := hd
  compare := by
    intro x y hxy
    have hg := hp.gap
    have hx : 0 < 1-|t x y|^2 := by nlinarith [abs_nonneg (t x y)]
    have hl := p.lower x y _ (abs_nonneg _) hxy le_rfl
    apply le_of_mul_le_mul_left _ (pow_pos hx m)
    refine (hu x y).trans ?_
    unfold factor
    rw [mul_left_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

theorem Smoothed.common (p : Smoothed t B H m a γ ε)
    (hc : 0 ≤ c) (hca : c ≤ a) (ha : a < 1) (he : 0 < ε) (hr : η ≤ γ) :
    Common t H c (threshold m c ε η) := by
  refine ⟨p.positive, p.symm, p.nn, ?_⟩
  intro x y hxy
  unfold threshold
  rw [div_le_iff₀ (pow_pos (show 0 < 1-c^2 by nlinarith) m), mul_comm (H x y)]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left hr he.le])
    (p.lower x y c hc hca hxy)

theorem choose_common {B' J' : S → S → ℝ}
    (p : Smoothed t B J m a γ ε) (q : Smoothed t B' J' m b δ ε)
    (hp : Bound t B a γ D) (hq : Bound t B' b δ E)
    (ha : a < 1) (hb : b < 1) (he : 0 < ε)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    ∃ H, Common t H c (threshold m c ε (min γ δ)) ∧
      (∀ x, H x x ≤ min D E) ∧ (∀ x y, (1-|t x y|^2)^m * H x y ≤ 1) := by
  rcases le_total D E with h | h
  · refine ⟨J,p.common hc hca ha he (min_le_left _ _),?_,p.upper⟩
    intro x
    rw [min_eq_left h]
    exact (sub_nonneg.mp (p.order.diag x)).trans (hp.diag x)
  · refine ⟨J',q.common hc hcb hb he (min_le_right _ _),?_,q.upper⟩
    intro x
    rw [min_eq_right h]
    exact (sub_nonneg.mp (q.order.diag x)).trans (hq.diag x)

variable [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  [μ.IsOpenPosMeasure] [Nonempty S] {k : ℝ} {f g : ℝ → ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → S} {y : κ → S}

def coeff (m : ℕ) := 1/(10*((m : ℝ)+1))
def loss (m : ℕ) (a γ D : ℝ) := cost a γ D (factor (coeff m) γ)

/-- The first conclusion is (3) with the actual list sizes.
The second eliminates both sizes, as used in (8). -/
theorem two_codes (h : SphereLaw μ t m k) (p : Input μ t f a γ D)
    (q : Input μ t g b δ E) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hx : Separated t a x) (hy : Separated t b y) :
    let I := (incidences t x y c * threshold m c (coeff m) (min γ δ))^2
    I ≤ (Fintype.card ι * loss m a γ D) * (Fintype.card κ * loss m b δ E) ∧
    I ≤ (rate a γ D * loss m a γ D) * (rate b δ E * loss m b δ E) := by
  obtain ⟨n,cut⟩ := cutoff_exists m (le_max_of_le_left p.positive.le)
    (max_lt p.strict q.strict)
  have hp := p.smooth h cut (le_max_left _ _)
  have hq := q.smooth h cut (le_max_right _ _)
  obtain ⟨H,hH,hd,hu⟩ := choose_common hp hq p.bound q.bound p.strict q.strict
    cut.pos hc hca hcb
  let X := hp.compare p.bound p.positive p.strict cut.pos
    (fun z => (hd z).trans (min_le_left _ _)) hu
  let Y := hq.compare q.bound q.positive q.strict cut.pos
    (fun z => (hd z).trans (min_le_right _ _)) hu
  have hL : 0 ≤ threshold m c (coeff m) (min γ δ) := by
    have h₁ := lt_min p.bound.gap q.bound.gap
    have h₂ : 0 < 1-c^2 := by nlinarith [p.strict]
    unfold threshold coeff
    positivity
  obtain ⟨_,_,v,_,ht⟩ := h.coords
  let z := Classical.ofNonempty (α := S)
  have hD := (p.bound.nn z z).trans (p.bound.diag z)
  have hE := (q.bound.nn z z).trans (q.bound.diag z)
  exact ⟨incidence hH hL (fun u i => v i u) ht hx hy X Y,
    incidence_abs hH hL (fun u i => v i u) ht hx hy X Y hD hE p.centered q.centered⟩

end Quantitative.Code
#print axioms Quantitative.Code.Smoothed.compare
#print axioms Quantitative.Code.choose_common
#print axioms Quantitative.Code.two_codes
