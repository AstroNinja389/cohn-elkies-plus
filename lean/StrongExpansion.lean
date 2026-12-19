import StrongEquator
import StrongPolynomial
import StrongSlice

/-! Conditional integration for polynomials in one transverse coordinate. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace Quantitative.Code

inductive Expansion : (ℝ → ℝ → ℝ) → Prop
  | term (g : ℝ → ℝ) (j : ℕ) (hg : Continuous g) :
    Expansion (fun u w => g u * w^j)
  | add {F G : ℝ → ℝ → ℝ} (hf : Expansion F) (hg : Expansion G) :
    Expansion (fun u w => F u w + G u w)

variable {F G : ℝ → ℝ → ℝ}

theorem Expansion.const (g : ℝ → ℝ) (hg : Continuous g) :
    Expansion (fun u _ => g u) := by
  simpa only [pow_zero,mul_one] using Expansion.term g 0 hg

theorem Expansion.mul (hf : Expansion F) (hg : Expansion G) :
    Expansion (fun u w => F u w * G u w) := by
  induction hf with
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact .add h₁ h₂
  | term f i hf =>
    induction hg with
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact .add h₁ h₂
    | term g j hg =>
      have he : (fun u w : ℝ => f u * w^i * (g u * w^j)) =
          fun u w => f u * g u * w^(i+j) := by
        funext u w
        rw [pow_add]
        ring
      rw [he]
      exact .term _ _ (hf.mul hg)

theorem Expansion.pow (hf : Expansion F) (j : ℕ) :
    Expansion (fun u w => F u w ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact .const _ continuous_const
  | succ j ih => simp only [pow_succ]; exact ih.mul hf

theorem Expansion.truncation (hf : Expansion F) (m n : ℕ) :
    Expansion (fun u w => trunc m n (F u w)) := by
  unfold trunc
  apply Expansion.pow
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact .const _ continuous_const
  | succ n ih => simp only [sum_range_succ]; exact ih.add ((hf.pow 2).pow n)

theorem Expansion.cont (hf : Expansion F) : Continuous F.uncurry := by
  induction hf with
  | term f j h => exact (h.comp continuous_fst).mul (continuous_snd.pow j)
  | add _ _ h₁ h₂ => exact h₁.add h₂

def averageZ (m : ℕ) (F : ℝ → ℝ → ℝ) (u : ℝ) :=
  ∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * F u (side u*z)

theorem Expansion.zcont (hf : Expansion F) (m : ℕ) : Continuous (averageZ m F) := by
  let f (u z : ℝ) := (1-z^2)^m * F u (side u*z)
  have hc : Continuous f.uncurry :=
    ((continuous_const.sub (continuous_snd.pow 2)).pow m).mul
      (hf.cont.comp (continuous_fst.prodMk
        (((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul continuous_snd)))
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

theorem Expansion.zadd (hf : Expansion F) (hg : Expansion G) (m : ℕ) (u : ℝ) :
    averageZ m (fun u w => F u w + G u w) u = averageZ m F u + averageZ m G u := by
  have hi {T : ℝ → ℝ → ℝ} (h : Expansion T) :
      IntegrableOn (fun z => (1-z^2)^m * T u (side u*z)) (Icc (-1 : ℝ) 1) :=
    (((continuous_const.sub (continuous_id.pow 2)).pow m).mul
      (h.cont.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))).integrableOn_Icc
  unfold averageZ
  simp only [mul_add]
  exact integral_add (hi hf) (hi hg)

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {m : ℕ} {u w : S → ℝ} {e : Fin (2*m+2) → S → ℝ}

theorem Equator.expand (h : Equator μ m u w e) (hf : Expansion F) :
    moment m 0 * (∫ x, F (u x) (w x) ∂μ) = ∫ x, averageZ m F (u x) ∂μ := by
  induction hf with
  | term f j hf =>
    have he (v : ℝ) : averageZ m (fun u w => f u * w^j) v =
        moment m j * (f v * side v^j) := by
      unfold averageZ moment
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [mul_pow]
      ring
    simp_rw [he, integral_const_mul]
    exact h.moment_eq j hf
  | @add F G hf hg h₁ h₂ =>
    have hi {T : ℝ → ℝ → ℝ} (ht : Expansion T) :
        Integrable (fun x => T (u x) (w x)) μ :=
      int_cont (ht.cont.comp (h.pole.prodMk h.axis))
    have hj {T : ℝ → ℝ → ℝ} (ht : Expansion T) :
        Integrable (fun x => averageZ m T (u x)) μ :=
      int_cont ((ht.zcont m).comp h.pole)
    simp_rw [hf.zadd hg]
    rw [integral_add (hi hf) (hi hg), integral_add (hj hf) (hj hg), mul_add, h₁, h₂]

theorem Equator.polynomial (h : Equator μ m u w e) {b : ℝ → ℝ} (hb : Continuous b)
    (t : ℝ) (n : ℕ) :
    moment m 0 * (∫ x, b (u x)*trunc m n (t*u x+side t*w x) ∂μ) =
      ∫ x, b (u x)*slice m n t (u x) ∂μ := by
  have ha : Expansion (fun u w => t*u + side t*w) := by
    refine .add (.const _ (continuous_const.mul continuous_id)) ?_
    simpa only [pow_one] using Expansion.term (fun _ => side t) 1 continuous_const
  have hg := (Expansion.const b hb).mul (ha.truncation m n)
  refine (h.expand hg).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [averageZ,slice]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [integrand, latitude]
  rw [← mul_assoc (side t), mul_left_comm]

end Quantitative.Code
#print axioms Quantitative.Code.Expansion.truncation
#print axioms Quantitative.Code.Equator.expand
#print axioms Quantitative.Code.Equator.polynomial
