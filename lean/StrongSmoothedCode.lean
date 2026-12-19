import StrongSphere

/-! Construction of the two kernels of §2 from the spherical input. -/
noncomputable section
open Real Set MeasureTheory Submodule
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  [μ.IsOpenPosMeasure] [Nonempty S] {m n : ℕ} {t : S → S → ℝ}
  {k a D γ s ε : ℝ} {b : ℝ → ℝ}

structure Smoothed (t B H : S → S → ℝ) (m : ℕ) (a γ ε : ℝ) : Prop where
  positive : PSD H
  order : PSD (fun x y => B x y - H x y)
  symm : ∀ x y, H x y = H y x
  nn : ∀ x y, 0 ≤ H x y
  upper : ∀ x y, (1-|t x y|^2)^m * H x y ≤ 1
  lower : ∀ x y c, 0 ≤ c → c ≤ a → c ≤ |t x y| →
    ε*γ/4 ≤ (1-c^2)^m * H x y

theorem Input.smooth (p : Input μ t b a γ D) (h : SphereLaw μ t m k)
    (cut : Cutoff m n s ε) (ha : a ≤ s) :
    Smoothed t (zonal t b) (Code.smooth μ (weight t m n k) (zonal t b)) m a γ ε := by
  let A := weight t m n k
  let B := zonal t b
  have hc : Features A := (Features.const h.pos).mul (h.coords.truncation m n)
  have hn (x y : S) : 0 ≤ A x y := by
    have := h.pos
    unfold A weight trunc
    positivity
  have hb (x : S) : Continuous (B x) := p.cont.comp (h.coords.continuous x)
  have hs (x y : S) : Code.smooth μ A B x y = Code.smooth μ A B y x :=
    h.swap y x (fun z => k * trunc m n z) b
      (continuous_const.mul (continuous_trunc m n)) p.cont
  obtain ⟨_,_,_,_,_,hp,hfull,he⟩ := p.gram
  obtain ⟨hpos,hord⟩ := smooth_order hc.positive hn hc.continuous
    (h.row n) hp hfull he hs
  refine ⟨hpos, hord, hs, ?_, ?_, ?_⟩
  · intro x y
    exact integral_nonneg (fun z => mul_nonneg (hn y z) (p.bound.nn x z))
  · intro x y
    rw [h.slice_eq _ _ p.cont]
    exact average_upper _ _ ⟨by linarith [abs_nonneg (t x y)],h.bound x y⟩
      (h.coords.continuous x) (fun z => abs_le.mp (h.bound x z)) (hb x)
      (p.bound.nn x) (p.mean x)
  · intro x y c hc' hca hct
    rw [h.slice_eq _ _ p.cont]
    exact cut.average_lower hc' (hca.trans ha) hct (h.bound x y) hca
      (h.coords.continuous x) (fun z => (abs_le.mp (h.bound x z)).2)
      (hb x) (p.bound.nn x) (p.shift_mean h x)

end Quantitative.Code
#print axioms Quantitative.Code.Input.smooth
