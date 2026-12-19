import StrongLocalShape
import StrongVerticalLoss

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem join_level {y t : ℝ} (hy : y ∈ levels) (ht : t ∈ uIcc (-y) (-2:ℝ)) :
    -t ∈ levels ∧ (-t ∈ Icc y 2 ∨ -t ∈ Icc 2 y) := by
  rcases le_total 2 y with h | h
  · rw [uIcc_of_le (neg_le_neg h)] at ht
    exact ⟨⟨by linarith [ht.2,level_two.1],by linarith [ht.1,hy.2]⟩,
      Or.inr ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩
  rw [uIcc_of_ge (neg_le_neg h)] at ht
  exact ⟨⟨by linarith [ht.2,hy.1],by linarith [ht.1,level_two.2]⟩,
    Or.inl ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩

variable {σ c y : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6) (hy : y ∈ levels)
    (hs : slopeA σ c y = 0)
include hσ hc hy hs

theorem join_energy {t : ℝ} (ht : t ∈ uIcc (-y) (-2:ℝ)) :
    energy σ c (-t) ≤ energy σ c 2 := by
  obtain ⟨hl,hh⟩ := join_level hy ht
  have he := support hσ hc hl level_two
  suffices 0 ≤ slopeA σ c (-t)*(2- -t) by linarith only [he,this,sq_nonneg (2- -t)]
  rcases hh with h | h
  · have hx := slope_rise hσ hc hy hl h.1
    exact mul_nonneg (by linarith [h.1]) (sub_nonneg.mpr h.2)
  have hx := slope_rise hσ hc hl hy h.2
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.2]) (sub_nonpos.mpr h.1)

theorem join_rate {s t : ℝ} (ht : t ∈ uIcc (-y) (-2:ℝ)) (hx : |s| = 0.0001)
    (hb : |slopeA σ c 2| ≤ 1.6e-7) :
    (action σ c (Path.xy s t)).re ≤ energy σ c y-1e-11 := by
  have hh := (portion_bounds hσ hc (join_level hy ht).1 hx.le).1.2
  have hp := congrArg (fun x : ℝ => x^2) hx
  rw [sq_abs] at hp
  rw [portion,line,neg_neg] at hh
  linarith only [hh,hp,join_energy hσ hc hy hs ht,loss hσ hc hy hb]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.join_rate
