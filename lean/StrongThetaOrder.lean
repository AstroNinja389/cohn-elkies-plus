import StrongLocalization

/-! The Fourier representation of the normalized finite theta sum
makes it increasing on the positive real axis. -/
noncomputable section
open Real MeasureTheory GaussianFourier GaussianCS
open scoped RealInnerProductSpace ComplexConjugate
namespace Quantitative.FourPoint

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def wave (a : ℝ) (x y ξ : V) :=
  (↑(exp (-π / a * ‖ξ‖^2)) : ℂ) * phase 1 (x-y) ξ

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem wave_integral {a : ℝ} (ha : 0 < a) (x y : V) :
    (∫ ξ, wave a x y ξ) =
      (↑(a ^ (Module.finrank ℝ V / 2 : ℝ)) : ℂ) * kernel a x y := by
  have hp : 0 < ((↑(π/a)) : ℂ).re := by simp; positivity
  rw [Complex.ofReal_cpow ha.le]
  unfold wave kernel
  convert integral_cexp_neg_mul_sq_norm_add hp (2 * π * Complex.I) (x-y) using 2
  · funext ξ
    rw [phase,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  · push_cast
    rw [div_div_cancel₀ (by exact_mod_cast Real.pi_ne_zero : (π:ℂ) ≠ 0)]
  · push_cast
    congr 1
    rw [mul_pow,Complex.I_sq]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h₀ : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    ring

theorem wave_integrable {a : ℝ} (ha : 0 < a) (x y : V) : Integrable (wave a x y) := by
  by_contra hn
  have he := wave_integral ha x y
  rw [integral_undef hn] at he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _) he.symm

variable {ι : Type} [Fintype ι]

def spectralSquare (X : ι → V) (a : ℝ) (ξ : V) :=
  ∑ i, ∑ j, wave a (X i) (X j) ξ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_square (X : ι → V) (a : ℝ) (ξ : V) :
    (spectralSquare X a ξ).re =
    exp (-π / a * ‖ξ‖^2) * ‖∑ i, phase 1 (X i) ξ‖^2 := by
  have hs (x y : V) : phase 1 (x-y) ξ = phase 1 x ξ * conj (phase 1 y ξ) := by
    unfold phase
    rw [← Complex.exp_conj,← Complex.exp_add,inner_sub_left]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub]
    congr 1
    ring
  unfold spectralSquare wave
  simp_rw [hs,← Finset.mul_sum,← map_sum,← Finset.sum_mul,Complex.mul_conj]
  rw [Complex.re_ofReal_mul,Complex.ofReal_re,Complex.sq_norm]

theorem wave_total (X : ι → V) {a : ℝ} (ha : 0 < a) :
    Integrable (spectralSquare X a) ∧ (∫ ξ, spectralSquare X a ξ) =
      (↑(a ^ (Module.finrank ℝ V / 2 : ℝ)) : ℂ) * finiteTheta X a := by
  have hi (i : ι) := integrable_finsetSum Finset.univ
    (fun j _ => wave_integrable ha (X i) (X j))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold spectralSquare finiteTheta
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => wave_integrable ha (X i) (X j)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => wave_integral ha _ _

theorem theta_order (X : ι → V) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X a).re ≤
    b ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X b).re := by
  obtain ⟨hi,he⟩ := wave_total X ha
  obtain ⟨hj,hf⟩ := wave_total X (ha.trans_le hab)
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,← he,← hf]
  change RCLike.re (∫ ξ, spectralSquare X a ξ) ≤ RCLike.re (∫ ξ, spectralSquare X b ξ)
  rw [← integral_re hi,← integral_re hj]
  apply integral_mono hi.re hj.re
  intro ξ
  change (spectralSquare X a ξ).re ≤ (spectralSquare X b ξ).re
  rw [wave_square,wave_square]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left pi_pos.le ha hab)

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.wave_square
#print axioms Quantitative.FourPoint.theta_order
