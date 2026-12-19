import StrongAlternative
import StrongFirstPayment
import StrongModel
import StrongLargeResidual
import StrongLastResidual

/-! Appendix A. Only bounds on the one-variable code rate are used.
There is no minimization or interval subdivision in this proof. -/
noncomputable section
open Real Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Code

theorem scalar_alternative {F : ℝ → ℝ} (hf : Envelope F)
    {r w M : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hm : 2 ≤ M) : Alternative F r w M := by
  intro Y Z H B C hY hZ hx hh hb hc hby hch hp
  have hw₀ : 0 < w := by linarith
  have hr₀ : 0 < r := by linarith
  have hM : 1/w ≤ M := by rw [div_le_iff₀ hw₀]; nlinarith
  rcases le_or_gt (A Y Z) 0.61 with h | h
  · left
    linarith only [model_small hf hr hr' hw hY hZ hx h,last_bound hf hm hb hc hh hby hch hp]
  have hy : 0 < Y := by
    refine lt_of_le_of_ne hY ?_
    intro he
    rw [← he] at h
    norm_num [A] at h
  have hz : 0 < Z := by
    refine lt_of_le_of_ne hZ ?_
    intro he
    rw [← he] at h
    norm_num [A] at h
  have h₀ := first_payment hf hr hr' hw hy hz h.le
  rcases lt_or_ge 0.5 C with hC | hC
  · left
    rcases last_large hf hm hb hC hch hp with h₁ | ⟨_,h₁,_⟩
    · linarith only [h₀,h₁]
    · linarith only [model_pair hr₀ hw₀ hy hz,hf.low h.le,h₁]
  have hc' := hf.small C hc hC
  rcases le_or_gt B 0.5 with hB | hB
  · left
    linarith only [h₀,hc',hf.small _ hb hB,mul_nonneg (by linarith : 0 ≤ M) hh]
  refine or_iff_not_imp_left.mpr ?_
  intro hn
  have hs : model w r Y Z + M*H < F (A Y Z) + F B := by linarith
  exact ⟨hy,hz,by linarith,by linarith,
    (large_residual hf hr hr' hw hM hy hz hh hB hby h.le hs).2.2⟩

end Quantitative.Code
#print axioms Quantitative.Code.scalar_alternative
