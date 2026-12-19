import StrongVerticalMinimum

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

variable {σ c : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6)
include hσ hc

theorem support {x y : ℝ} (hx : x ∈ levels) (hy : y ∈ levels) :
    energy σ c x+slopeA σ c x*(y-x)+0.1*(y-x)^2 ≤ energy σ c y := by
  let F (t : ℝ) := energy σ c t-slopeA σ c x*(t-x)-0.1*(t-x)^2
  let f (t : ℝ) := slopeA σ c t-slopeA σ c x-0.2*(t-x)
  have hd (t : ℝ) (ht : t ∈ levels) : HasDerivAt F (f t) t := by
    have hi := (hasDerivAt_id' t).sub_const x
    have he := ((energy_d hσ hc ht).fun_sub (hi.const_mul (slopeA σ c x))).fun_sub
      ((hi.fun_pow 2).const_mul 0.1)
    convert he using 1
    unfold f
    norm_num
    ring
  have hm {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (h : a < b) :
      ∃ t ∈ Ioo a b, t ∈ levels ∧ f t*(b-a) = F b-F a := by
    have hs : Icc a b ⊆ levels := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F f h
      (fun _ hz => (hd _ (hs hz)).continuousAt.continuousWithinAt)
      (fun _ hz => hd _ (hs (Ioo_subset_Icc_self hz)))
    exact ⟨t,ht,hs (Ioo_subset_Icc_self ht),(eq_div_iff (sub_pos.mpr h).ne').mp he⟩
  suffices F x ≤ F y by unfold F at this; linarith only [this]
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨t,ht,h₁,h₂⟩ := hm hx hy h
    have hp : 0 ≤ f t := by unfold f; linarith only [slope_rise hσ hc hx h₁ ht.1.le]
    linarith only [h₂,mul_nonneg hp (sub_nonneg.mpr h.le)]
  · rw [h]
  obtain ⟨t,ht,h₁,h₂⟩ := hm hy hx h
  have hp : f t ≤ 0 := by unfold f; linarith only [slope_rise hσ hc h₁ hx ht.2.le]
  linarith only [h₂,mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr h.le)]

theorem loss {y : ℝ} (hy : y ∈ levels) (hs : |slopeA σ c 2| ≤ 1.6e-7) :
    energy σ c 2-6.4e-14 ≤ energy σ c y := by
  have hl := support hσ hc level_two hy
  have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hh
  linarith only [hl,hh,sq_nonneg (y-2+5*slopeA σ c 2)]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.support
#print axioms Quantitative.Saddle.loss
