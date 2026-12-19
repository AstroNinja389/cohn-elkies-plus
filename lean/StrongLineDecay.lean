import StrongClosedStrip
import StrongCurve

noncomputable section
open Real Set Filter Topology MeasureTheory
open Complex (I)
namespace Quantitative.Central

def row (f : ℂ → ℂ) (t s : ℝ) := f (Path.xy s t)

structure Decays (f : ℂ → ℂ) : Prop where
  diff : ∀ w ∈ wall, DifferentiableAt ℂ f w
  bound : ∃ M b : ℝ, 0 ≤ M ∧ 0 < b ∧ ∀ w ∈ wall, ‖f w‖ ≤ M*exp (-b*w.re^2)

theorem row_mem {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 0) (s : ℝ) : Path.xy s t ∈ wall := by
  simpa [wall] using ht

variable {f : ℂ → ℂ} {t : ℝ}

theorem Decays.row_cont (h : Decays f) (ht : t ∈ Icc (-2:ℝ) 0) :
    Continuous (row f t) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (h.diff _ (row_mem ht s)).continuousAt.comp (f := fun x => Path.xy x t) (x := s)
    (show ContinuousAt (fun x => Path.xy x t) s by unfold Path.xy; fun_prop)

theorem Decays.integrable (h : Decays f) (ht : t ∈ Icc (-2:ℝ) 0) :
    Integrable (row f t) := by
  obtain ⟨M,b,hM,hb,hh⟩ := h.bound
  apply ((integrable_exp_neg_mul_sq hb).const_mul M).mono'
    (h.row_cont ht).aestronglyMeasurable
  exact Eventually.of_forall fun s => by simpa [row] using hh _ (row_mem ht s)

theorem Decays.side (h : Decays f) (ht : t ∈ Icc (-2:ℝ) 0)
    {s : ℝ → ℝ} (hs : ∀ x : ℝ, (s x)^2 = x^2) :
    Tendsto (fun x : ℝ => Path.vert f (s x) t 0) atTop (𝓝 0) := by
  obtain ⟨M,b,hM,hb,hh⟩ := h.bound
  have he : Tendsto (fun x : ℝ => exp (-b*x^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hb)) |>.congr'
      (Eventually.of_forall fun x => by simp)
  have hl := (he.const_mul M).mul_const |0-t|
  rw [mul_zero,zero_mul] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall ?_) hl
  intro x
  rw [Path.vert,norm_mul,Complex.norm_I,one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le ht.2] at hy
  have hu : y ∈ Icc (-2:ℝ) 0 := ⟨ht.1.trans hy.1.le,hy.2⟩
  simpa only [Path.xy_re,hs] using hh _ (row_mem hu (s x))

end Quantitative.Central
#print axioms Quantitative.Central.Decays.integrable
#print axioms Quantitative.Central.Decays.side
