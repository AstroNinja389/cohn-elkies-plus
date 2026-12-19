import StrongPoleGap

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem Jdiff {s t a : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1) (ha : 2 ≤ a) :
    (t-s)*((a^2-1)/(a^2+1)^2) ≤ Jpart a t - Jpart a s := by
  have hp : 0 < a := by linarith
  have hh : Jpart a t - Jpart a s =
      (t-s)*((a^2-t*s)/((a^2+t^2)*(a^2+s^2))) := by
    unfold Jpart
    field_simp
    ring
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  refine div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) ?_
  rw [sq (a^2+1)]
  exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)

theorem Jfirst {s t a : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1)
    (ha : 2 ≤ a) (hb : a ≤ 4) :
    (t-s)*(15/289) ≤ Jpart a t - Jpart a s := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht)) (Jdiff hs ht hu ha)
  rw [le_div_iff₀ (by positivity)]
  have he : a^2 ≤ 16 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 15*a^2-19 by nlinarith)]

theorem pole_rise {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1) (n : ℕ) :
    0 ≤ (term (line y s) n).im - (term (line y t) n).im := by
  have hh {a : ℝ} (ha : 2 ≤ a) : 0 ≤ Jpart a t - Jpart a s :=
    (mul_nonneg (sub_nonneg.mpr ht)
      (div_nonneg (show 0 ≤ a^2-1 by nlinarith) (sq_nonneg _))).trans (Jdiff hs ht hu ha)
  have hl := mul_nonneg (pole_weights n).2.1 (hh (a := pole n+y) (by linarith [pole_min n,hy.1]))
  have hr : 0 ≤ (1-2/pole n)*(Jpart (pole n-y) t-Jpart (pole n-y) s) := by
    cases n with
    | zero => norm_num [pole]
    | succ n => exact mul_nonneg (pole_weights _).1 (hh (by unfold pole; push_cast; linarith [hy.2]))
  rw [← neg_sub_neg (term (line y t) n).im (term (line y s) n).im,term_im,term_im,← mul_sub]
  exact mul_nonneg (by positivity) (by linarith only [hl,hr])

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Jfirst
#print axioms Quantitative.Saddle.pole_rise
