import StrongMixedIncidence

/-! Isolate a quadratic polynomial in dimension in the two-list bound. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative.Code

def oneCost (a γ : ℝ) :=
  ((1-a)/γ) * (80*(1-a)/γ^2 + 1 + 1/a)

def prefactor (a b γ δ : ℝ) := 20 * (oneCost a γ + oneCost b δ) / min γ δ

variable {a b γ δ c D E I : ℝ}

theorem oneCost_nn (ha : 0 < a) (ha' : a < 1) (hg : 0 < γ) :
    0 ≤ oneCost a γ := by
  have := sub_pos.mpr ha'
  unfold oneCost
  positivity

theorem product_cost (m : ℕ) (ha : 0 < a) (ha' : a < 1) (hg : 0 < γ) (hd : 0 ≤ D) :
    0 ≤ rate a γ D * loss m a γ D ∧
    rate a γ D * loss m a γ D ≤ (m+1 : ℝ) * oneCost a γ * D^2 := by
  have := sub_pos.mpr ha'
  have he : (m+1 : ℝ) * oneCost a γ * D^2 =
      rate a γ D * loss m a γ D + rate a γ D * (m * (1+1/a)*D) := by
    unfold oneCost loss cost factor coeff rate
    field_simp
    ring
  rw [he]
  unfold loss cost factor coeff rate
  exact ⟨by positivity,le_add_of_nonneg_right (by positivity)⟩

theorem poly_bound (m : ℕ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hg : 0 < γ) (hh : 0 < δ)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hc : 0 ≤ c) (hca : c ≤ a)
    (hi : (I * threshold m c (coeff m) (min γ δ))^2 ≤
      (rate a γ D * loss m a γ D) * (rate b δ E * loss m b δ E)) :
    I ≤ prefactor a b γ δ * (m+1 : ℝ)^2 * D * E * (1-c^2)^m := by
  have hu := oneCost_nn ha ha' hg
  have hv := oneCost_nn hb hb' hh
  have hm := lt_min hg hh
  have ht : 0 < 1-c^2 := by nlinarith
  obtain ⟨_,h₁⟩ := product_cost m ha ha' hg hd
  obtain ⟨h₂,h₃⟩ := product_cost m hb hb' hh he
  have h₄ := hi.trans (mul_le_mul h₁ h₃ h₂ (by positivity))
  let z := (m+1 : ℝ)*D*E
  have hs : (I * threshold m c (coeff m) (min γ δ))^2 ≤
      ((oneCost a γ + oneCost b δ)/2 * z)^2 := by
    refine h₄.trans ?_
    have h₅ := sq_nonneg ((oneCost a γ - oneCost b δ)*z)
    unfold z at *
    linarith only [h₅]
  have hz : 0 ≤ z := by unfold z; positivity
  have h₆ : I * threshold m c (coeff m) (min γ δ) ≤
      (oneCost a γ + oneCost b δ)/2 * z :=
    le_of_sq_le_sq hs (by positivity)
  have hp : 0 < threshold m c (coeff m) (min γ δ) := by
    unfold threshold coeff
    positivity
  apply le_of_mul_le_mul_right _ hp
  refine h₆.trans_eq ?_
  unfold z prefactor threshold coeff
  field_simp
  ring

end Quantitative.Code
#print axioms Quantitative.Code.product_cost
#print axioms Quantitative.Code.poly_bound
