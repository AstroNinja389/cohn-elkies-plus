import StrongGramTarget

/-! A class shares one neighborhood and one threshold dimension.
The exponent uses the data of any member of the class. -/
noncomputable section
open Real Filter Topology Quantitative.Angle
namespace Quantitative.Code

def ClassEstimate (m : ℕ) (η δ : ℝ) (U : Set Sample) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → Fin 4 → Space m) (p : I → Sample),
    Legal v → (∀ i, matrix (v i) = matrix (p i).2) →
    (∀ i, p i ∈ U) → (∀ i, mismatch (p i) ≤ δ) →
    ∀ i, ∃ k, (Fintype.card I : ℝ) ≤
      distinctSites v k * exp (dim m * (target (p i) + η))

theorem ClassEstimate.shrink {m : ℕ} {η δ ε : ℝ} {U : Set Sample}
    (h : ClassEstimate m η δ U) (he : ε ≤ δ) : ClassEstimate m η ε U := by
  intro I _ v p hv hp hu hm
  exact h v p hv hp hu (fun i => (hm i).trans he)

theorem local_estimate {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) (q : Sample) (h : admissible q.1) :
    ∃ U ∈ 𝓝 q, ∃ δ > 0, ∀ᶠ m : ℕ in atTop, ClassEstimate m η δ U := by
  rcases le_or_gt (mismatch q) 0 with he | he
  · obtain ⟨k,s,hs',hh⟩ := exact_sample hk hg hs h he (show 0 < η/2 by positivity)
    let U : Set Sample := {p | matrix p.2 ∈ s ∧ target q-η/2 < target p}
    have h₁ : ∀ᶠ p in 𝓝 q, matrix p.2 ∈ s := gram_cont.continuousAt hs'
    have h₂ : ∀ᶠ p in 𝓝 q, target q-η/2 < target p :=
      target_cont h (lt_mem_nhds (by linarith : target q-η/2 < target q))
    have hu : U ∈ 𝓝 q := h₁.and h₂
    refine ⟨U,hu,1,one_pos,?_⟩
    filter_upwards [hh] with m hm
    intro I _ v p hv hp hu' _ i
    refine ⟨k,(hm v hv (fun j => (hp j).symm ▸ (hu' j).1)).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (dim_pos _).le
    linarith only [(hu' i).2]
  · have hh := half_lt_self he
    refine ⟨{p | mismatch q/2 < mismatch p},mismatch_cont.continuousAt (lt_mem_nhds hh),
      mismatch q/2,by positivity,Eventually.of_forall ?_⟩
    intro m I _ v p _ _ hu hm i
    exact False.elim ((not_lt_of_ge (hm i)) (hu i))

end Quantitative.Code
#print axioms Quantitative.Code.local_estimate
