import StrongEnvelope

noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

variable {F : ℝ → ℝ} {Y Z B H r w M : ℝ}

theorem large_residual (h : Envelope F) (hr : 0.92 ≤ r) (hr' : r ≤ 1)
    (hw : 0.75 ≤ w) (hM : 1/w ≤ M) (hY : 0 < Y) (hZ : 0 < Z)
    (hH : 0 ≤ H) (hB : 0.5 < B) (hBY : B ≤ Y+H)
    (ha : 0.61 ≤ A Y Z) (hf : model w r Y Z + M*H < F (A Y Z) + F B) :
    1 < A Y Z ∧ 0.62 < B ∧ deficit Y Z B H r w M < 0.021 := by
  have hr₀ : 0 < r := by linarith
  have hw₀ : 0 < w := by linarith
  have hb : 0 < B := by linarith
  have he := deficit_eq hY hZ hr₀ hw₀ hb H M
  have hh := deficit_split hr₀ hw₀ hM hY hZ hb hH hBY
  have hs : (entropy (Y/w) + entropy (Z/(r*w)))/2 < F (A Y Z) - L (A Y Z) + 0.038 := by
    linarith only [hf,he,hh,h.half hB hw]
  have h₁ : 1 < A Y Z := by
    by_contra! h'
    rcases le_total (A Y Z) 0.92 with ha' | ha'
    · have hq := harmonic_input hY hZ hr hw ha' (show (1:ℝ) ≤ 1.5 by norm_num)
        (by norm_num) (by norm_num)
      have ht := entropy_lower (show (0:ℝ) < 1/1.5 by norm_num) (by norm_num)
      rw [show (1:ℝ)/1.5 = 2/3 by norm_num] at hq ht
      linarith only [ht,hq,hs,h.low ha]
    · have hq := harmonic_input hY hZ hr hw h' (show (1:ℝ) ≤ 1.38 by norm_num)
        (by norm_num) (by norm_num)
      have ht := entropy_lower (show (0:ℝ) < 1/1.38 by norm_num) (by norm_num)
      rw [show (1:ℝ)/1.38 = 50/69 by norm_num] at hq ht
      linarith only [ht,hq,hs,h.high _ (show 0.84 ≤ A Y Z by linarith)]
  have ht := h.top _ h₁.le
  have h₂ : 0.62 < B := by
    by_contra! h'
    have hq := deficit_line hr hr' hw hM hY hZ hB.le (by linarith) hH hBY
    linarith only [hf,he,ht,hq,h.full hB h']
  exact ⟨h₁,h₂,by linarith only [hf,he,ht,h.mid B h₂.le]⟩

end Quantitative.Angle
#print axioms Quantitative.Angle.large_residual
