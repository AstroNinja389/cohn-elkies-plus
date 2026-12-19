import StrongRates
import StrongScalar
import StrongProposition

/-! Proposition 1 for a limiting Gram matrix. All geometric inputs
are now reduced to bounds on single spherical codes and the
construction of their kernels. -/
noncomputable section
open Real Quantitative.Angle Quantitative.FourPoint
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem proposition_one {g : ℝ → ℝ} (hk : KLRate)
    (hg : Remainder g) (hs : SphereRates g)
    {r w M : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hM : 2 ≤ M)
    (v : Fin 4 → V) {x Z H : ℝ} (hx : 0 < x)
    (hv : ∀ i, ‖v i‖^2 = x)
    (h₁ : ‖v 0+v 1‖^2 = 4*Z) (h₂ : ‖v 2+v 3‖^2 = 4*Z)
    (h₃ : ‖v 0+v 1-(v 2+v 3)‖^2 = 4*H)
    {η : ℝ} (hη : 0 < η) :
    Counts (matrix v)
      (model w r (x-Z) Z + M*H + 4.4*exp (-8*reference r w) + η) := by
  have hm : 1/(2*w) ≤ M := by rw [div_le_iff₀ (by linarith : 0 < 2*w)]; nlinarith
  exact four_centers (fun t _ => firstRate_bound hk hs t) hg hs hr hr' hw hm
    (scalar_alternative (rate_envelope hg) hr hr' hw hM) v hx hv h₁ h₂ h₃ hη

end Quantitative.Code
#print axioms Quantitative.Code.proposition_one
