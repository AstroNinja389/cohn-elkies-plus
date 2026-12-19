import StrongMakeWindows
import StrongPhysicalIntegral

/-! Join the compact spherical estimates, the physical contour, the
auxiliary weight and both Fourier tails to the density argument. -/
noncomputable section
open Real Filter Quantitative.Angle Quantitative.Central Quantitative.Tail
namespace Quantitative

theorem assemble_windows {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z)
    {P : ℂ → ℂ} {l c : ℝ} (h : PhysicalData P l c)
    {δ a b t K : ℝ} (hd : 0 < δ) (ha : 0 < a) (hb : a ≤ b) (htop : b < t) (hu : t < 1+4*δ)
    (hk₁ : peak (1+4*δ) < K) (hk₂ : -5e-10 ≤ K)
    (hpos : ∀ᶠ d : ℕ in atTop, PositiveWindows P d δ a b t K)
    {u v E : ℝ} (hu' : 0 < u) (hv : 0 < v) (he : 0 ≤ E)
    (h₀ : ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode (family P) d) u v E) :
    WindowEstimates := by
  obtain ⟨n₁,h₁⟩ := h.main_bound hk hg hs hc
  obtain ⟨n₂,h₂⟩ := test_physical hg hs hd (show (0:ℝ) < 1e-11 by norm_num)
  have hw := make_windows h.potential hd ha hb htop hu hk₁ hk₂ h.pos h.bottom
  refine ⟨family P,family (test δ),u,v,E,hu',hv,he,?_⟩
  filter_upwards [h₀,hw,hpos,eventually_ge_atTop n₁,eventually_ge_atTop n₂,
    eventually_gt_atTop 0] with d hz hwd hp hd₁ hd₂ hd₀
  refine ⟨hz,h.potential.gaussian hd₀,(test_potential hd).gaussian hd₀,hwd hp,?_⟩
  intro p hdim
  subst d
  exact ⟨h₁ p hd₁,by rw [mul_comm (1e-11:ℝ)]; exact h₂ p hd₂⟩

end Quantitative
#print axioms Quantitative.assemble_windows
