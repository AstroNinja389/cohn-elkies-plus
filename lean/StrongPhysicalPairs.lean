import StrongMeanPairs
import StrongQuadruples

noncomputable section
open Real Filter Quantitative.Angle
namespace Quantitative.Code

variable {d : ℕ} {I : Type} [Fintype I]

def separationSq (X : I → Quantitative.Space d) (p : I × I) :=
  π^2 * ‖X p.1-X p.2‖^2 / d

def nearPairs (X : I → Quantitative.Space d) (t : ℝ) :=
  Finset.univ.filter (fun p => separationSq X p ≤ t)

def PhysicalRate (d : ℕ) (T η : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (X : I → Quantitative.Space d),
    (∀ i j, i ≠ j → 2*radius d ≤ dist (X i) (X j)) →
    ∀ t : ℝ, 1 ≤ t → t ≤ T → ((nearPairs X t).card : ℝ) ≤
      Fintype.card I * exp (d*(L t+η))

theorem physical_rate {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {η T : ℝ} (ht : 1 ≤ T) (he : 0 < η) :
    ∀ᶠ d : ℕ in atTop, PhysicalRate d T η := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 ((mean_pairs hg hs ht (show 0 < η/2 by positivity)).and
    (label_loss 2 |L T| (by norm_num) (abs_nonneg _) he))
  refine eventually_atTop.2 ⟨2*m₀+4,?_⟩
  intro d hd I _ X hx t h₁ h₂
  let m := (d-3)/2
  have hm : m₀ ≤ m := by unfold m; omega
  have h₄ : d ≤ 2*m+4 := by unfold m; omega
  have h₅ : 2*m+4 ≤ d+1 := by unfold m; omega
  obtain ⟨e⟩ := inclusion h₄ h₅
  have h₆ : (d:ℝ) ≤ dim m := by unfold dim; exact_mod_cast h₄
  have h₇ : dim m ≤ (d:ℝ)+1 := by unfold dim; exact_mod_cast h₅
  have hp := (hm₀ m hm).1 (scaled e ∘ X)
    (fun i j hij => scaled_sep e (by omega) (hx i j hij)) t h₁ h₂
  have hq : closePairs (scaled e ∘ X) t = nearPairs X t := by
    ext b
    unfold closePairs nearPairs
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Function.comp_apply,scaled_sub,scaled_norm,separationSq]
  rw [hq,mul_comm (2:ℝ),mul_assoc] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left ((hm₀ m hm).2 _ _
    ((L_mono (by linarith) h₂).trans (le_abs_self _)) h₆ h₇) (Nat.cast_nonneg _))

end Quantitative.Code
#print axioms Quantitative.Code.physical_rate
