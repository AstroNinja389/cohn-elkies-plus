import StrongOrbitHaar

noncomputable section
open Real MeasureTheory Quantitative.Code SpherePacking.Alternative
namespace Quantitative.Orbit

variable {n : ℕ}

theorem continuous_act (x : S n) : Continuous (fun g => act g x) :=
  (orthogonalAction_continuous (x:Ambient n)).subtype_mk _

theorem row_mean [NeZero n] {F : S n → S n → ℝ} (h : Continuous (Function.uncurry F))
    (x : S n) :
    (∫ y, haar F x y ∂probability (Ambient n)) =
      ∫ z, ∫ y, F z y ∂probability (Ambient n) ∂probability (Ambient n) := by
  let μ := probability (Ambient n)
  let ν := (radialOrthogonalHaar n).inv
  let _ : IsProbabilityMeasure ν := ⟨by
    change (radialOrthogonalHaar n).inv Set.univ = 1
    simp [Measure.inv_apply]⟩
  let f := fun z => ∫ y, F z y ∂μ
  have hc : Continuous f := by
    simpa [f] using continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
  have hw : Continuous (Function.uncurry fun (y : S n) (g : O n) =>
      F (act g x) (act g y)) :=
    h.comp (((continuous_act x).comp continuous_snd).prodMk (action_cont n))
  unfold haar
  rw [integral_integral_swap_of_hasCompactSupport hw (HasCompactSupport.of_compactSpace _)]
  have he (g : O n) :
      (∫ y, F (act g x) (act g y) ∂μ) = f (act g x) :=
    invariant_probability (orthogonalLinearIsometry g) (F (act g x))
  change (∫ g, ∫ y, F (act g x) (act g y) ∂μ ∂ν) = ∫ z, f z ∂μ
  simp_rw [he]
  have hs (z : S n) : (∫ g, f (act g z) ∂ν) = ∫ g, f (act g x) ∂ν := by
    obtain ⟨k,hk⟩ := orthogonal_transitive
      (show ‖(x : Ambient n)‖ = ‖(z : Ambient n)‖ by simp [norm_eq_of_mem_sphere])
    have hz : z = act k x := Subtype.ext hk.symm
    rw [hz]
    simp_rw [← act_mul]
    exact integral_mul_right_eq_self (fun g => f (act g x)) k
  have hv : Continuous (Function.uncurry fun (z : S n) (g : O n) => f (act g z)) :=
    hc.comp (action_cont n)
  have ht := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := ν) hv
    (HasCompactSupport.of_compactSpace _)
  have hi (g : O n) : (∫ z, f (act g z) ∂μ) = ∫ z, f z ∂μ :=
    invariant_probability (orthogonalLinearIsometry g) f
  simp_rw [hs,hi,integral_const,probReal_univ,one_smul] at ht
  exact ht

end Quantitative.Orbit
#print axioms Quantitative.Orbit.row_mean
