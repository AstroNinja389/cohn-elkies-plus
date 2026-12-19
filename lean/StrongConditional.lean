import StrongSlice

/-! A coordinate-free version of the last integration in §2. The
shifted first moment suffices. No tail probability is needed. -/
noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Code

theorem slice_cont (m n : ℕ) (t : ℝ) : Continuous (slice m n t) := by
  let f (u z : ℝ) := integrand m n t u z
  have hc : Continuous f.uncurry := by
    have hu : Continuous (fun p : ℝ × ℝ => side p.1) :=
      (continuous_const.sub (continuous_fst.pow 2)).sqrt
    have hv : Continuous (fun p : ℝ × ℝ => latitude t p.1 p.2) :=
      (continuous_const.mul continuous_fst).add
        ((continuous_const.mul hu).mul continuous_snd)
    exact ((continuous_const.sub (continuous_snd.pow 2)).pow m).mul
      ((continuous_trunc m n).comp hv)
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {s t ε a b γ : ℝ} {m n : ℕ} {u f : S → ℝ}

def average (μ : Measure S) (m n : ℕ) (t : ℝ) (u f : S → ℝ) :=
  (∫ x, f x * slice m n t (u x) ∂μ) / 2

theorem average_upper (m n : ℕ) (ht : t ∈ Icc (-1 : ℝ) 1) (hu : Continuous u)
    (hu' : ∀ x, u x ∈ Icc (-1 : ℝ) 1) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hm : ∫ x, f x ∂μ = 1) :
    (1-t^2)^m * average μ m n t u f ≤ 1 := by
  have ha : Integrable (fun x => f x * slice m n t (u x)) μ :=
    int_cont (hf.mul ((slice_cont m n t).comp hu))
  have h := integral_mono (ha.const_mul ((1-t^2)^m)) ((int_cont hf).const_mul 2)
    (fun x => by
      change _ * (f x * _) ≤ 2 * f x
      linarith only [mul_le_mul_of_nonneg_right (slice_upper m n ht (hu' x)) (hn x)])
  rw [integral_const_mul, integral_const_mul, hm] at h
  unfold average
  linarith

theorem Cutoff.average_lower (h : Cutoff m n s ε) (ha : 0 ≤ a) (has : a ≤ s)
    (hat : a ≤ t) (ht : t ≤ 1) (hab : a ≤ b) (hu : Continuous u)
    (hu' : ∀ x, u x ≤ 1) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hm : γ ≤ ∫ x, (u x - b)*f x ∂μ) :
    ε*γ/4 ≤ (1-a^2)^m * average μ m n t u f := by
  have he := h.pos
  have ha' : 0 ≤ 1-a^2 := by nlinarith
  have hi : Integrable (fun x => f x * slice m n t (u x)) μ :=
    int_cont (hf.mul ((slice_cont m n t).comp hu))
  have hj : Integrable (fun x => (u x-b)*f x) μ :=
    int_cont ((hu.sub continuous_const).mul hf)
  have hk := integral_mono (hj.const_mul (ε/2)) (hi.const_mul ((1-a^2)^m))
    (fun x => by
      change ε/2*((u x-b)*f x) ≤ (1-a^2)^m * (f x * slice m n t (u x))
      have hh : ε/2*(u x-b) ≤ (1-a^2)^m * slice m n t (u x) := by
        rcases le_total b (u x) with hx | hx
        · exact le_trans (mul_le_of_le_one_right (by positivity) (by linarith [hu' x]))
            (h.slice_lower ha has hat ht (hab.trans hx) (hu' x))
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))
            (mul_nonneg (pow_nonneg ha' m) (slice_nn _ _ _ _))
      linarith only [mul_le_mul_of_nonneg_right hh (hn x)])
  rw [integral_const_mul, integral_const_mul] at hk
  unfold average
  linarith only [hk, mul_le_mul_of_nonneg_left hm he.le]

end Quantitative.Code
#print axioms Quantitative.Code.average_upper
#print axioms Quantitative.Code.Cutoff.average_lower
