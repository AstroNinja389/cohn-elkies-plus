import StrongOffDiagonal
import StrongQuadruples

/-! Combining the count of four centers with the Gaussian identity.
The only remaining packing-specific hypothesis below is the real
theta estimate. -/
noncomputable section
open Real Filter Quantitative.Angle
namespace Quantitative.FourPoint

theorem geometric_theta {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) {η : ℝ} (hη : 0 < η) {P : Set Code.Parameters}
    (hc : IsCompact P) (had : ∀ p ∈ P, Code.admissible p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, ∀ (M : Mesh) (p : Cell), n ≤ p.dim →
    ∀ (z : ℂ) (r t c S H : ℝ), 0 < z.re → 0 < r → 0 < alphaAt z.re r → 0 < t →
    p.sites.Nonempty →
    (∀ y, 1-M.left ≤ y → y ≤ 1+M.right →
      Code.parametersAt z.re r (GaussianCS.width (alphaAt z.re r) t) y ∈ P) →
    π/(4*z.re) * (1/(M.N:ℝ)) ≤ ε →
    -rate (1-M.left) ≤ c → -rate (1+M.right) ≤ c →
    log (GaussianCS.width (alphaAt z.re r) t / t) / 4 +
      (valueAt z.re r + (Code.incidenceLoss z.re r + η) + 5/(2*M.N)) / 2 ≤ c →
    1 ≤ S →
    (∀ y, 1-M.left ≤ y → y ≤ 1+M.right →
      (z.re/y) ^ (p.dim / 2 : ℝ) * (p.gaussianSum (↑(z.re/y))).re ≤ S) →
    exp ((p.dim / 2 : ℝ) * H) * ‖p.gaussianSum (z - Complex.I*t) - 1‖ ≤
      2 * (2 * ((M.N:ℝ)+1))^2 * S *
        exp ((p.dim / 2 : ℝ) * (shiftCost H z + c)) + exp ((p.dim / 2 : ℝ) * H) := by
  obtain ⟨ε,he,hu⟩ := Code.quadruples hk hg hs hη hc had
  obtain ⟨n,hn⟩ := eventually_atTop.1 hu
  refine ⟨ε,he,n,?_⟩
  intro M p hd z r t c S H ha hr hu ht hne hp hδ hl hh hcost hS hθ
  exact off_diagonal M p H ha hr hu ht hne (hn _ hd M _ _ _ ha hp hδ) hl hh hcost hS hθ

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.geometric_theta
