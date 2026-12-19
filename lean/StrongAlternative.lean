import StrongOrdered

/-! Composition of the two counting arguments. The scalar implication
is exactly the remaining alternative in Appendix A, with redundant
strict inequalities on A and B omitted. -/
noncomputable section
open Real Quantitative.Angle Quantitative.FourPoint
open scoped RealInnerProductSpace
namespace Quantitative.Code

def Alternative (F : ℝ → ℝ) (r w M : ℝ) : Prop :=
  ∀ Y Z H B C : ℝ, 0 ≤ Y → 0 ≤ Z → 0 < Y+Z → 0 ≤ H → 0 ≤ B → 0 ≤ C →
    B ≤ Y+H → C ≤ 4*H → B*C ≤ 4*H*Y →
    F (A Y Z) + F B + F C - M*H ≤ model w r Y Z ∨
    (0 < Y ∧ 0 < Z ∧ 0 < B ∧ C ≤ 1/2 ∧ deficit Y Z B H r w M < 0.021)

def Counts (G : Gram4) (T : ℝ) : Prop := ∃ k, CountAt k G T

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ordered_count {F g : ℝ → ℝ}
    (hF : ∀ x, 0 ≤ x → ShellRate x (F x))
    (hg : Remainder g) (hs : SphereRates g)
    {r w M : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hM : 1/(2*w) ≤ M) (hA : Alternative F r w M)
    {u v c d : V} {Y Z H : ℝ} (h : Ordered u v c d Y Z H)
    {η : ℝ} (hη : 0 < η) :
    Counts (matrix (four u v c d))
      (model w r Y Z + M*H + 4.4*exp (-8*reference r w) + η) := by
  let G := matrix (four u v c d)
  let a := firstVector u v
  let b := secondVector u v c
  let e := lastVector u v c d
  have he : form G e e = lastSq u v c d := by
    unfold G e
    rw [length_eq,last_eq,lastSq]
  have hY : 0 ≤ Y := h.half ▸ sq_nonneg _
  have hZ : 0 ≤ Z := h.center ▸ sq_nonneg _
  have hH : 0 ≤ H := by linarith [h.error,sq_nonneg (‖c+d-(2:ℝ) • u‖)]
  obtain ⟨hb,hl,hb',hl',hp⟩ := h.bounds
  rcases hA Y Z H _ _ hY hZ h.nonzero hH hb hl hb' hl' hp with h₁ | h₂
  · have hh (t : Coeff4) : ShellRate (form G t t) (F (form G t t)) :=
      hF _ (by unfold G; rw [length_eq]; positivity)
    have ht := first_class (first_residual u v) (second_residual u v c)
      (last_residual u v c d) (hh a) (hh b) (hh e) hη
    refine ⟨0, ht.mono ?_⟩
    rw [he]
    unfold G a b
    rw [h.first,h.second]
    linarith only [h₁,exp_pos (-8*reference r w)]
  · obtain ⟨hy,hz,hb₀,hc,hD⟩ := h₂
    exact ⟨2,mixed_class hg hs hy hz hr hr' hw _ _ H M h.chooseC h.chooseW hH hM
      hb₀ hD h.leading (last_residual u v c d).lead (he.trans_le hc) hη⟩

end Quantitative.Code
#print axioms Quantitative.Code.ordered_count
