import StrongOrbitZonal

noncomputable section
open Real Set MeasureTheory Quantitative.Code SpherePacking.Alternative
namespace Quantitative.Orbit

theorem gram_div {X : Type} [TopologicalSpace X] {B : X → X → ℝ} (hb : FiniteGram B)
    {M : ℝ} (hm : 0 < M) : FiniteGram (fun x y => B x y / M) := by
  obtain ⟨E,_,_,_,p,hp,_,h⟩ := hb
  have he (x y : X) : B x y / M = inner ℝ (√(M⁻¹) • p x) (√(M⁻¹) • p y) := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
      sq_sqrt (by positivity),h,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  exact finite_gram _ (continuous_const.smul hp) ((Submodule.fg_iff_finiteDimensional _).mpr
    inferInstance)

variable {m : ℕ} {a γ M k D : ℝ}

theorem divide (F : S (2*m+4) → S (2*m+4) → ℝ)
    (hF : FiniteGram (haar F)) (hsh : FiniteGram
      (fun x y => (dot x y - a - γ)*haar F x y))
    (ha : 0 < a) (ha' : a < 1) (hg : 0 < γ) (hm : 0 < M)
    (he : ∀ x, (∫ y, haar F x y ∂probability (Ambient (2*m+4))) = M)
    (hn : ∀ x y, 0 ≤ F x y) (hd : ∀ x, haar F x x ≤ k) (hD : k ≤ D*M) :
    ∃ b, Input (probability (Ambient (2*m+4))) dot b a γ D := by
  have hf := gram_div hF hm
  obtain ⟨b,hb,h⟩ := zonal_form (m := m) (EuclideanSpace.basisFun _ ℝ)
    (gram_cont hf) (fun R x y => by rw [rotate])
  refine ⟨b,ha,ha',hb,h.symm ▸ hf,?_,?_⟩
  · intro x
    change (∫ y, zonal dot b x y ∂probability (Ambient (2*m+4))) = 1
    rw [h,integral_div,he,div_self hm.ne']
  · rw [h]
    refine ⟨hg,ha'.le,fun x y => div_nonneg
      (integral_nonneg (fun _ => hn _ _)) hm.le,fun x => (div_le_iff₀ hm).mpr
        ((hd x).trans hD),?_⟩
    simp_rw [← mul_div_assoc]
    exact gram_psd (gram_div hsh hm)

end Quantitative.Orbit
#print axioms Quantitative.Orbit.divide
