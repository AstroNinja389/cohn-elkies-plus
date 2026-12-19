import StrongUniformClasses
import StrongPadding

/-! The finite-dimensional geometric bound required in the Gaussian
argument. Uniformity includes odd dimension and arbitrary finite lists. -/
noncomputable section
open Real Filter Topology Quantitative.Angle Quantitative.FourPoint
namespace Quantitative.Code

def parametersAt (a r Q y : ℝ) : Parameters :=
  (π*y/(4*a),widthAt a r,r,4*Q/π)

def incidenceLoss (a r : ℝ) := 4.4*exp (-8*reference r (widthAt a r))

variable {ι : Type} {d m : ℕ}

theorem scaled_target (e : Inclusion d (2*m+4)) (X : ι → Quantitative.Space d)
    (b : Pairs ι) (a r Q y : ℝ) :
    target (sample (parametersAt a r Q y) (scaled e ∘ X) b) =
    geomRate d a r Q y X b + incidenceLoss a r := by
  rw [sample_target]
  have h₁ (u : Diff ι) : difference (scaled e ∘ X) u = scaled e (difference X u) :=
    scaled_sub _ _ _
  have hz : (‖difference (scaled e ∘ X) b.1‖^2 + ‖difference (scaled e ∘ X) b.2‖^2)/8 =
      Zval d X b := by
    rw [h₁,h₁,scaled_norm,scaled_norm,Zval]
    ring
  have hh : ‖difference (scaled e ∘ X) b.1 - difference (scaled e ∘ X) b.2‖^2/4 =
      Hval d X b := by
    rw [h₁,h₁,scaled_sub,scaled_norm,Hval]
    ring
  rw [hz,hh]
  rfl

theorem finite_quadruples {P : Set Parameters} {η ε : ℝ} (hd : 0 < d)
    (e : Inclusion d (2*m+4))
    (h : ∀ p ∈ P, PartitionBound m d η ε p)
    (M : Mesh) {a r Q : ℝ} (ha : 0 < a)
    (hp : ∀ y, 1-M.left ≤ y → y ≤ 1+M.right → parametersAt a r Q y ∈ P)
    (he : π/(4*a) * (1/(M.N:ℝ)) ≤ ε) :
    Quadruples M (Quantitative.Space d) d a r Q (incidenceLoss a r + η) := by
  intro c _ I _ X hs hx
  have hn := M.node_bounds c
  have hb (i : I) : |‖(scaled e ∘ X) i‖^2 - π*M.node c/(4*a)| ≤ ε := by
    rw [Function.comp_apply,scaled_error e ha]
    exact (mul_le_mul_of_nonneg_left (hx i) (by positivity)).trans he
  obtain ⟨l,k,j,g,hl,hk,hh⟩ := h _ (hp _ hn.1 hn.2) (scaled e ∘ X)
    (fun i j hij => scaled_sep e hd (hs i j hij)) hb
  refine ⟨l,k,j,g,hl,hk,?_⟩
  intro i u b hmem
  have ht := hh i u b hmem
  rwa [scaled_target,add_assoc] at ht

theorem quadruples {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) {P : Set Parameters} (hc : IsCompact P)
    (ha : ∀ p ∈ P, admissible p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop, ∀ (M : Mesh) (a r Q : ℝ), 0 < a →
      (∀ y, 1-M.left ≤ y → y ≤ 1+M.right → parametersAt a r Q y ∈ P) →
      π/(4*a) * (1/(M.N:ℝ)) ≤ ε →
      Quadruples M (Quantitative.Space d) d a r Q (incidenceLoss a r + η) := by
  obtain ⟨ε,he,hu⟩ := uniform_classes hk hg hs hη hc ha
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hu
  refine ⟨ε,he,eventually_atTop.2 ⟨2*m₀+4,?_⟩⟩
  intro d hd M a r Q h₁ h₂ h₃
  let m := (d-3)/2
  have hm : m₀ ≤ m := by unfold m; omega
  have h₄ : d ≤ 2*m+4 := by unfold m; omega
  have h₅ : 2*m+4 ≤ d+1 := by unfold m; omega
  obtain ⟨e⟩ := inclusion h₄ h₅
  have h₆ : (d:ℝ) ≤ dim m := by unfold dim; exact_mod_cast h₄
  have h₇ : dim m ≤ (d:ℝ)+1 := by unfold dim; exact_mod_cast h₅
  exact finite_quadruples (P := P) (by omega) e
    (fun p hp => hm₀ m hm p hp d h₆ h₇) M h₁ h₂ h₃

end Quantitative.Code
#print axioms Quantitative.Code.scaled_target
#print axioms Quantitative.Code.finite_quadruples
#print axioms Quantitative.Code.quadruples
