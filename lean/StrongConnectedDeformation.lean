import StrongPathPrimitive

/-! A connected set of good points suffices for a contour estimate.
No parametrization or uniform bound on the length of a chosen path
is needed. The constant is independent of the analytic function. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Quantitative.Path

def link (U : Set ℂ) (x y : ℂ) : Prop :=
  ∃ K : ℝ, ∀ (f : ℂ → ℂ) (B : ℝ), (∀ z ∈ U, DifferentiableAt ℂ f z ∧ ‖deriv f z‖ ≤ B) →
    ‖f y-f x‖ ≤ K*B

theorem connected_bound {U S : Set ℂ} (hu : IsOpen U) (hs : IsPreconnected S)
    (hin : S ⊆ U) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : link U x y := by
  refine hs.induction₂ (link U) ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu a (hin ha)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b h
    refine ⟨‖b-a‖,?_⟩
    intro f B hf
    rw [mul_comm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := ball a r)
      (fun z hz => (hf z (hb hz)).1) (fun z hz => (hf z (hb hz)).2)
      (convex_ball a r) (mem_ball_self hr) h
  · rintro a b c _ _ _ ⟨K,hk⟩ ⟨L,hl⟩
    refine ⟨L+K,fun f B hf => ?_⟩
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f b) _).trans (add_le_add (hl _ _ hf) (hk _ _ hf))
  rintro a b _ _ ⟨K,hk⟩
  exact ⟨K,fun f B hf => by rw [norm_sub_rev]; exact hk _ _ hf⟩

theorem Domain.contour {D U S : Set ℂ} (hd : Domain D) (hu : IsOpen U)
    (hs : IsPreconnected S) (hin : S ⊆ U) (hud : U ⊆ D)
    {a b : ℝ} (ha : (a:ℂ) ∈ S) (hb : (b:ℂ) ∈ S)
    (hr : ∀ s ∈ uIcc a b, (s:ℂ) ∈ D) :
    ∃ K : ℝ, ∀ (f : ℂ → ℂ) (B : ℝ), DifferentiableOn ℂ f D →
    (∀ z ∈ U, ‖f z‖ ≤ B) → ‖∫ s : ℝ in a..b, f s‖ ≤ K*B := by
  obtain ⟨K,hk⟩ := connected_bound hu hs hin ha hb
  refine ⟨K,?_⟩
  intro f B hf hB
  have hc : ContinuousOn (fun s : ℝ => f s) (uIcc a b) :=
    hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hr
  have he (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => primitive f t) (f s) s :=
    (hd.derivative hf (hr s hs)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hc.intervalIntegrable]
  exact hk _ _ fun z hz => ⟨(hd.derivative hf (hud hz)).differentiableAt,
    by rw [(hd.derivative hf (hud hz)).deriv]; exact hB z hz⟩

end Quantitative.Path
#print axioms Quantitative.Path.connected_bound
#print axioms Quantitative.Path.Domain.contour
