import StrongThetaLoss

/-! Uniform complex theta estimate from the three spherical inputs.
The right hand side is the maximum of the two tail rates, the
stationary four-point rate, and the diagonal rate, plus any slack. -/
noncomputable section
open Real Filter Quantitative.Angle
namespace Quantitative.FourPoint

theorem cancellation_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) {η l L R : ℝ} (hη : 0 < η) (h₀ : 0 < l)
    (hl : 0 < L) (hl' : L < 1) (hr : 0 < R) (hr' : R ≤ 1)
    {P : Set Code.Parameters} (hc : IsCompact P) (had : ∀ p ∈ P, Code.admissible p) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty →
    ∀ (z : ℂ) (r t c H : ℝ), l ≤ z.re → z.re ≤ 1-L → 0 < r → 0 < alphaAt z.re r → 0 < t →
    (∀ y, 1-L ≤ y → y ≤ 1+R →
      Code.parametersAt z.re r (GaussianCS.width (alphaAt z.re r) t) y ∈ P) →
    -rate (1-L) ≤ c → -rate (1+R) ≤ c →
    log (GaussianCS.width (alphaAt z.re r) t / t) / 4 +
      (valueAt z.re r + Code.incidenceLoss z.re r) / 2 ≤ c →
    exp ((p.dim / 2 : ℝ) * H) * ‖p.gaussianSum (z - Complex.I*t) - 1‖ ≤
      exp ((p.dim / 2 : ℝ) * (max (shiftCost H z + c) H + η)) := by
  obtain ⟨ε,he,n₁,h₁⟩ := geometric_theta hk hg hs (show 0 < η/4 by positivity) hc had
  obtain ⟨M,hL,hR,hm,hε⟩ := choose_mesh h₀ he hη hl hl' hr hr'
  obtain ⟨n₂,h₂⟩ := real_theta hg hs (show 0 < η/8 by positivity)
    (show 0 < l/2 by positivity) one_pos
  let C := (2*((M.N:ℝ)+1))^2
  obtain ⟨n₃,h₃⟩ := eventually_atTop.1 (const_absorb (4*C+1) (show 0 < η/4 by positivity))
  refine ⟨n₁+n₂+n₃,?_⟩
  intro p hd hne z r t c H ha hu hpr hpu ht hp ht₁ ht₂ hcost
  have hh := real_factor h₀ ha hu hr' hη (h₂ p (by omega) hne)
  have hS : 1 ≤ 2*exp (p.dim*(η/8)) := by
    linarith [one_le_exp_iff.mpr (show 0 ≤ p.dim*(η/8) by positivity)]
  have he' := h₁ M p (by omega) z r t (c+η/4) _ H (h₀.trans_le ha) hpr hpu ht hne
    (by rwa [hL,hR]) (hε _ ha) (by rw [hL]; linarith) (by rw [hR]; linarith)
    (by linarith only [hm,hcost]) hS (by rwa [hL,hR])
  rw [← add_assoc (shiftCost H z) c] at he'
  exact he'.trans (theta_loss (Nat.cast_nonneg _) hη (sq_nonneg _) (h₃ _ (by omega)))

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.cancellation_bound
