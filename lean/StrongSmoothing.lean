import StrongAverage

/-! Smoothing by a positive integral operator gives both matrix inequalities
on each finite list, including lists with repeated points. -/
noncomputable section
open MeasureTheory Submodule Finset
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : S → S → ℝ} {p : S → V}

def smooth (μ : Measure S) (A B : S → S → ℝ) (x y : S) :=
  applyKernel μ A (B x) y

theorem smooth_order (ha : PositiveIntegral μ A) (hn : ∀ x y, 0 ≤ A x y)
    (hc : ∀ x, Continuous (A x)) (hm : ∀ x, (∫ y, A x y ∂μ) ≤ 1)
    (hp : Continuous p) (hfull : span ℝ (Set.range p) = ⊤)
    (hb : ∀ x y, B x y = inner ℝ (p x) (p y))
    (hs : ∀ x y, smooth μ A B x y = smooth μ A B y x) :
    PSD (smooth μ A B) ∧ PSD (fun x y => B x y - smooth μ A B x y) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let q (x : S) := ∫ y, A x y • p y ∂μ
  have he (v : V) (x : S) :
      inner ℝ v (q x) = applyKernel μ A (fun y => inner ℝ v (p y)) x := by
    unfold q applyKernel
    have hi : Integrable (fun y => A x y • p y) μ := int_cont ((hc x).smul hp)
    rw [← integral_inner hi]
    simp_rw [real_inner_smul_right]
  have hq (x y : S) : smooth μ A B x y = inner ℝ (p x) (q y) := by
    rw [he, smooth, show B x = (fun z => inner ℝ (p x) (p z)) from funext (hb x)]
  obtain ⟨T,ht,ht'⟩ := extend_pairing (q := q) hfull (by
    intro x y
    rw [real_inner_comm, ← hq, ← hq, hs])
  have hv (v : V) (h : v ≠ 0) (r : ℝ) (hr : T v = r • v) : 0 ≤ r ∧ r ≤ 1 := by
    obtain ⟨z,hz⟩ := test_nonzero hfull h
    apply averaged_eigenvalue ha hn hc hm
      (show Continuous (fun x => inner ℝ v (p x)) from continuous_const.inner hp) hz
    intro x
    rw [← he, ← ht', ← ht v (p x), hr, real_inner_smul_left]
  have energy (I : Type) [Fintype I] (x : I → S) (a : I → ℝ) :
      0 ≤ ∑ i, ∑ j, a i * a j * smooth μ A B (x i) (x j) ∧
      (∑ i, ∑ j, a i * a j * smooth μ A B (x i) (x j)) ≤
        ∑ i, ∑ j, a i * a j * B (x i) (x j) := by
    simp only [hq, hb, gram_sum]
    simpa only [map_sum, map_smul, ht'] using spectral_bounds ht hv (∑ i, a i • p (x i))
  refine ⟨fun I _ x a => (energy I x a).1, ?_⟩
  intro I _ x a
  simp only [mul_sub, sum_sub_distrib]
  exact sub_nonneg.mpr (energy I x a).2

end Quantitative.Code
#print axioms Quantitative.Code.smooth_order
