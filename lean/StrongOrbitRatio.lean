import StrongOrbitMass

noncomputable section
open Real Set Matrix MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

theorem ratio {X J : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype J]
    (μ : Measure X) [IsProbabilityMeasure μ] {P : X → Matrix J J ℝ}
    {c : X → ℝ} {d k D : ℝ} (hd : 0 < d) (hk : d ≤ k)
    (hp : ∀ i j, Continuous (fun x => P x i j))
    (h : ∀ x, Scaled (P x) (c x) k) (hm : 0.8 ≤ ∫ x, c x ∂μ)
    (hD : 2 * ((Fintype.card J : ℝ)/d) ≤ D) :
    let M := ∫ x, ∫ y, trace ((P x)ᵀ * (P y)) ∂μ ∂μ
    0 < M ∧ k ≤ D*M := by
  intro M
  have ha := mass_pair μ P hp
  simp_rw [pair_trace,fun x => (h x).tr,integral_mul_const] at ha
  have hk' : 0 < k := hd.trans_le hk
  have h₁ : k^2 ≤ 2*((Fintype.card J:ℝ)*M) := by
    have hu : 0.8*k ≤ (∫ x, c x ∂μ)*k := mul_le_mul_of_nonneg_right hm hk'.le
    have hv := pow_le_pow_left₀ (by positivity) hu 2
    change ((∫ x, c x ∂μ)*k)^2 ≤ (Fintype.card J:ℝ)*M at ha
    nlinarith only [hv,ha,sq_nonneg k]
  have h₂ : 0 < M := by
    by_contra! hM
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hM
    linarith [sq_pos_of_pos hk']
  refine ⟨h₂,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hD h₂.le)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hd]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left hk hk'.le]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.ratio
