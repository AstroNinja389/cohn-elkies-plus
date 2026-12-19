import StrongPhaseSlope

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem descending {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hs : ∀ t ∈ Ioo a b, g t ≤ 0) : f b ≤ f a := by
  rcases hab.eq_or_lt with he | he
  · rw [he]
  obtain ⟨x,hx,heq⟩ := exists_hasDerivAt_eq_slope f g he
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [eq_div_iff (sub_pos.mpr he).ne'] at heq
  linarith only [heq,mul_nonpos_of_nonpos_of_nonneg (hs x hx) (sub_nonneg.mpr hab)]

theorem short_drop {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) (hu : s ≤ 1) :
    basePhase y s-basePhase y 0 ≤ -0.008*y*s^2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => basePhase y x+0.008*y*x^2)
      (baseSlope y t+0.016*y*t) t := by
    convert (base_deriv hy t).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul (0.008*y)) using 1
    norm_num
    ring
  have ht := descending hs hd (fun t ht =>
    by linarith only [slope_bound hy ht.1.le (ht.2.trans_le hu)])
  linarith only [ht]

theorem positive_drop {y s : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (hs : 0 ≤ s) :
    basePhase y s-basePhase y 0 ≤ -0.008*y*min (s^2) 1 := by
  rcases le_total s 1 with hu | hu
  · rw [min_eq_left (by nlinarith : s^2 ≤ 1)]
    exact short_drop hy hs hu
  rw [min_eq_right (by nlinarith : 1 ≤ s^2)]
  have he := descending hu (base_deriv hy) (fun t ht =>
    slope_nonpos hy (by linarith [ht.1] : 0 ≤ t))
  linarith only [he,short_drop hy (show (0:ℝ) ≤ 1 by norm_num) le_rfl]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.positive_drop
