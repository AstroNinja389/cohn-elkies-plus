import StrongFibers

/-! Uniform projected counts in the small-deficit range, including the
multiplicity of last centers. -/
noncomputable section
open Real MeasureTheory Module Filter Topology
namespace Quantitative.Code
open Quantitative.Angle

def UniformProjected (m : ℕ) (x y z δ T : ℝ) : Prop :=
  ∀ {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
    (v : ι → Space m) (w : κ → Space m) (u : χ → Space m)
    (p : χ → ι × κ), Projected v w u p x y z δ →
      (Fintype.card χ : ℝ) ≤ exp (dim m*T)

theorem shrink_ball {m : ℕ} {a b η : ℝ} (h : BallBound m b η)
    (hab : a ≤ b) : BallBound m a η := by
  intro I _ v hv hs
  exact h v (fun i => (hv i).trans (by linarith))
    (fun i j h => le_trans (by linarith) (hs i j h))

theorem projected_estimate {x y z F G η : ℝ} (hx : 1/2 < x) (hy : 1/2 < y)
    (p : KernelRate (cutoffAt x) F) (q : KernelRate (cutoffAt y) G)
    (hc : cosine x y z ≤ min (cutoffAt x) (cutoffAt y)) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      UniformProjected m x y z δ (F + G + log (1-cosine x y z ^ 2)/2 + η) := by
  have ht : 0 < η/3 := by positivity
  have h₀ : 0 ≤ cosine x y z := by unfold cosine; positivity
  have hx' : 0 < x := by linarith
  have ha : cutoffAt x < 1 := sub_lt_self _ (by positivity)
  obtain ⟨hl,hr⟩ := le_min_iff.mp hc
  obtain ⟨c,hc₀,hc₁,hc₂,hc₃⟩ := lower_cutoff h₀ (hl.trans_lt ha) ht
  obtain ⟨A,B,hA,hB,hinc⟩ := rate_incidence p q hc₀ (hc₁.trans hl) (hc₁.trans hr) ha ht
  obtain ⟨s,hs,hball⟩ := small_ball ht
  have hp : ∀ᶠ δ in 𝓝 (0:ℝ),
      δ < s ∧ Allow x A δ ∧ Allow y B δ ∧
        (c = 0 ∨ c*√((x+δ)*(y+δ)) ≤ |z|-δ) :=
    (gt_mem_nhds hs).and ((allow_eventually hx hA).and
      ((allow_eventually hy hB).and (cosine_eventually hx hy hc₂)))
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hds,ha₁,ha₂,ha₃⟩ :=
    (hpos.and (hp.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hd,?_⟩
  filter_upwards [hinc,hball] with m hi hb
  intro ι κ χ _ _ _ v w u f h
  exact (h.bound ha₁ ha₂ ((h₀.trans hl).trans_lt hA) ((h₀.trans hr).trans_lt hB)
    hc₀ ha₃ (shrink_ball hb hds.le) hi).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (dim_pos m).le))

end Quantitative.Code
namespace Quantitative.Angle
open Quantitative.Code Quantitative.FourPoint

theorem uniform_mixed {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {Y Z r w : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (C D H M : ℝ) (hc : Z-H/2 ≤ C) (hcd : 0 ≤ C*D) (hH : 0 ≤ H)
    (hM : 1/(2*w) ≤ M) (hB : 0 < residual Y Z C D)
    (hcost : deficit Y Z (residual Y Z C D) H r w M < 0.021)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      UniformProjected m (diagonal (Y+Z) C D) (diagonal (Y+Z) C (-D)) (mixed Y Z C D)
        δ (model w r Y Z + M*H + 4.4 * exp (-8*reference r w) + η) := by
  let x := diagonal (Y+Z) C D
  let y := diagonal (Y+Z) C (-D)
  let z := mixed Y Z C D
  obtain ⟨h₁,h₂,h₃⟩ := incidence_condition hY hZ hr hr' hw C D H M hc hcd hH hM hB hcost
  have hy : 1/2 < y := h₁.trans_le h₂
  have hc' : cosine x y z ≤ min (cutoffAt x) (cutoffAt y) := h₃.le
  let T := L x + g x + (L y + g y) + log (1-cosine x y z ^ 2)/2
  have ht := mixed_count hg hY hZ hr hr' hw C D H M T hc hcd hH hM hB hcost
    (fun _ _ _ => le_rfl)
  obtain ⟨δ,hd,hu⟩ := projected_estimate h₁ hy (hs x h₁) (hs y hy) hc' hη
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu] with m hm
  intro ι κ χ _ _ _ v₁ v₂ v₃ p h
  have hb : (Fintype.card χ : ℝ) ≤ exp (dim m * (T+η)) := hm v₁ v₂ v₃ p h
  exact hb.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [ht])
    (dim_pos m).le))

end Quantitative.Angle
#print axioms Quantitative.Code.projected_estimate
#print axioms Quantitative.Angle.uniform_mixed
