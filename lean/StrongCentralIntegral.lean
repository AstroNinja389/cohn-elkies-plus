import StrongRateDomain
import StrongConnectedDeformation

/-! A connected region where the scalar exponent is strictly below
the target implies an exponentially small integral over the original
real interval. The domain can depend on the fixed perturbation. -/
noncomputable section
open Real Set Filter Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Central

def crossing (P : ℂ → ℂ) (a b A : ℝ) : Prop :=
  ∃ D S : Set ℂ, Chart P D ∧ (∀ s ∈ uIcc a b, (s:ℂ) ∈ D) ∧ IsPreconnected S ∧
    (a:ℂ) ∈ S ∧ (b:ℂ) ∈ S ∧ ∀ z ∈ S, z ∈ D ∧ contourRate P z < A

theorem crossing.integral {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {P : ℂ → ℂ} {a b A B : ℝ} (h : crossing P a b A) (hab : A < B) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty →
    ‖∫ s : ℝ in a..b, offLine P p s‖ ≤ exp ((p.dim/2:ℝ)*B) := by
  obtain ⟨D,S,hd,hr,hc,ha,hb,hu⟩ := h
  obtain ⟨K,hk⟩ := hd.domain.contour (hd.open_rate A) hc
    (show S ⊆ {z ∈ D | contourRate P z < A} from fun _ hz => hu _ hz)
    (fun _ hz => hz.1) ha hb hr
  obtain ⟨n₁,h₁⟩ := arc_theta hg hs (show 0 < (B-A)/2 by linarith)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.1 (const_absorb K (show 0 < (B-A)/4 by linarith))
  refine ⟨n₁+n₂,?_⟩
  intro p hdim hne
  have he (z : ℂ) (hz : z ∈ D ∧ contourRate P z < A) :
      ‖Rectangle.wave p (H+P) Z z‖ ≤ exp ((p.dim/2:ℝ)*(A+(B-A)/2)) := by
    rw [Rectangle.wave_abs,Pi.add_apply]
    have hi := h₁ p (by omega) hne _ (Z_pos (hd.inside hz.1)) (H z + P z).re
    exact hi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add hz.2.le le_rfl) (by positivity)))
  have ht := hk _ _ (hd.wave_diff p) he
  simp_rw [real_wave] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (h₂ p.dim (by omega)) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  ring

end Quantitative.Central
#print axioms Quantitative.Central.crossing.integral
