import StrongOdd
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A coordinate marginal in odd dimension, by polynomial approximation. -/
noncomputable section
open Real Set MeasureTheory Module
namespace Quantitative.Code

theorem poly_expansion (p : Polynomial ℝ) :
    Expansion (fun _ z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact .add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact .term (fun _ => a) n continuous_const

theorem moment_bounds (m : ℕ) : 0 ≤ moment m 0 ∧ moment m 0 ≤ 2 := by
  have hc : Continuous (fun z : ℝ => (1-z^2)^m * z^0) :=
    ((continuous_const.sub (continuous_id.pow 2)).pow m).mul (continuous_id.pow 0)
  constructor
  · refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
    rw [← side_sq hx]
    positivity
  · have hh : (∫ _x in Icc (-1:ℝ) 1, (1:ℝ)) = 2 := by
      rw [setIntegral_const, volume_real_Icc, smul_eq_mul]; norm_num
    rw [← hh]
    refine setIntegral_mono_on hc.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc fun x hx => ?_
    rw [pow_zero,mul_one]
    exact pow_le_one₀ (by rw [← side_sq hx]; positivity) (by nlinarith)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {m : ℕ}

theorem marginal_lower (hdim : finrank ℝ V = 2*m+3) (y : UnitSphere V)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * f z) ≤
      moment m 0 * (∫ v, f (dot y v) ∂probability V) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn
    (η/4) (by positivity)
  let g (z : ℝ) := p.eval z + η/4
  have hg : Continuous g := p.continuous.add continuous_const
  have he : Expansion (fun _ z => g z) := (poly_expansion p).add
    (.const _ continuous_const)
  have hc : Continuous (fun z : ℝ => (1-z^2)^m) :=
    (continuous_const.sub (continuous_id.pow 2)).pow m
  have h₁ : (∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * f z) ≤
      ∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * g z := by
    refine setIntegral_mono_on (hc.mul hf).integrableOn_Icc (hc.mul hg).integrableOn_Icc
      measurableSet_Icc fun z hz => ?_
    apply mul_le_mul_of_nonneg_left _ (by rw [← side_sq hz]; positivity)
    unfold g
    linarith [(abs_lt.mp (hp z hz)).1]
  rw [← coordinate_poly hdim y he] at h₁
  have hfc : Integrable (fun v => f (dot y v)) (probability V) :=
    int_cont (hf.comp (axis_cont (y:V)))
  have hgc : Integrable (fun v => g (dot y v)) (probability V) :=
    int_cont (hg.comp (axis_cont (y:V)))
  have h₂ := integral_mono hgc (hfc.add (integrable_const (η/2))) (fun v => by
    change p.eval (dot y v) + η/4 ≤ f (dot y v) + η/2
    linarith [(abs_lt.mp (hp _ (abs_le.mp (dot_bound y v)))).2])
  simp only [Pi.add_apply] at h₂
  rw [integral_add hfc (integrable_const _)] at h₂
  simp only [integral_const,probReal_univ,one_smul] at h₂
  obtain ⟨hm,hm'⟩ := moment_bounds m
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hm, mul_le_mul_of_nonneg_right hm' hη.le]

end Quantitative.Code
#print axioms Quantitative.Code.poly_expansion
#print axioms Quantitative.Code.moment_bounds
#print axioms Quantitative.Code.marginal_lower
