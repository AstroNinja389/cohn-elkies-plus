import StrongRateDomain

noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace Quantitative.Central

theorem curve_reflect (s : ℝ) : curve (-s) = conj (curve s) := by
  by_cases hn : s = 0
  · simp [hn,curve,show (2:ℂ)=1+1 from (one_add_one_eq_two).symm]
  simp only [curve,ite_eq_right hn,ite_eq_right (neg_ne_zero.mpr hn),mul_neg,neg_div,
    tanh_neg,div_neg,neg_neg,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul]

theorem real_conj_deriv {f : ℝ → ℂ} {s : ℝ} {a : ℂ} (h : HasDerivAt f a s) :
    HasDerivAt (fun t => conj (f t)) (conj a) s :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem deriv_Z_reflect (s : ℝ) : -deriv Z (↑(-s:ℝ)) = conj (deriv Z s) := by
  have hh := ((Z_diff (real_strip (-s))).hasDerivAt.comp_ofReal).scomp s (hasDerivAt_id' s).neg
  have hk := real_conj_deriv (Z_diff (real_strip s)).hasDerivAt.comp_ofReal
  simp only [Function.comp_def,neg_smul,one_smul,Z_line,curve_reflect] at hh
  simp only [Z_line] at hk
  exact hh.unique hk

theorem H_reflect (s : ℝ) : H (↑(-s:ℝ)) = conj (H s) := by
  let f (t : ℝ) := H (↑(-t:ℝ))-conj (H t)
  have he (t : ℝ) : HasDerivAt f 0 t := by
    have hh := (H_deriv (real_strip (-t))).comp_ofReal.scomp t (hasDerivAt_id' t).neg
    have hk := real_conj_deriv (H_deriv (real_strip t)).comp_ofReal
    have hl := hh.sub hk
    simp only [Function.comp_def,neg_smul,one_smul,r_line,curve_even,map_mul,map_inv₀,
      Complex.conj_ofReal,← deriv_Z_reflect,mul_neg,sub_self] at hl
    exact hl
  have hh := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) s 0
  simpa [f,sub_eq_zero] using hh

theorem theta_reflect (p : Cell) (z : ℂ) : p.gaussianSum (conj z) = conj (p.gaussianSum z) := by
  simp only [Cell.gaussianSum,map_div₀,map_sum,Complex.conj_tsum,map_natCast,
    ← Complex.exp_conj,map_mul,map_neg,map_pow,Complex.conj_ofReal]

theorem off_reflect {P : ℂ → ℂ} (hp : ∀ s : ℝ, P (↑(-s:ℝ)) = conj (P s))
    (p : Cell) (s : ℝ) : offLine P p (-s) = conj (offLine P p s) := by
  simp only [offLine,family,hp,H_reflect,curve_reflect,theta_reflect,map_mul,map_sub,
    map_one,← Complex.exp_conj,Complex.conj_ofReal,map_add]

theorem interval_reflect {f : ℝ → ℂ} (hf : ∀ s, f (-s) = conj (f s))
    {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in -b..-a, f x‖ = ‖∫ x in a..b, f x‖ := by
  rw [← intervalIntegral.integral_comp_neg]
  simp_rw [hf]
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    integral_conj,RCLike.norm_conj]

end Quantitative.Central
#print axioms Quantitative.Central.H_reflect
#print axioms Quantitative.Central.off_reflect
#print axioms Quantitative.Central.interval_reflect
