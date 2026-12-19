import StrongAxisSlope

/-! A cubic remainder estimate for a complex function on a horizontal line. -/
noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem increment {f g : ℝ → ℂ} {s C : ℝ}
    (hd : ∀ t, |t| ≤ |s| → HasDerivAt f (g t) t)
    (hb : ∀ t, |t| ≤ |s| → ‖g t‖ ≤ C) :
    ‖f s-f 0‖ ≤ C*|s| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x hx => (hd x (abs_le.mpr hx)).hasDerivWithinAt)
    (fun x hx => hb x (abs_le.mpr hx)) (convex_Icc (-|s|) |s|)
    (show (0:ℝ) ∈ Icc (-|s|) |s| by simp [abs_nonneg]) (abs_le.mp (le_refl |s|))
  simpa using hh

theorem quadratic_error {f g h : ℝ → ℂ} {s C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t, |t| ≤ |s| → HasDerivAt f (g t) t)
    (hg : ∀ t, |t| ≤ |s| → HasDerivAt g (h t) t)
    (hb : ∀ t, |t| ≤ |s| → ‖h t‖ ≤ C) :
    ‖f s-f 0-s*g 0‖ ≤ C*|s|^2 := by
  let F (t : ℝ) := f t-t*g 0
  have hd (t : ℝ) (ht : |t| ≤ |s|) : HasDerivAt F (g t-g 0) t := by
    simpa [F] using (hf t ht).fun_sub (((hasDerivAt_id' (↑t:ℂ)).comp_ofReal).mul_const (g 0))
  have he (t : ℝ) (ht : |t| ≤ |s|) : ‖g t-g 0‖ ≤ C*|s| :=
    (increment (fun u hu => hg u (hu.trans ht)) (fun u hu => hb u (hu.trans ht))).trans
      (mul_le_mul_of_nonneg_left ht hc)
  have hh := increment hd he
  simpa [F,sub_right_comm (f s),sq,mul_assoc] using hh

theorem cubic_error {f g h j : ℝ → ℂ} {s C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t, |t| ≤ |s| → HasDerivAt f (g t) t)
    (hg : ∀ t, |t| ≤ |s| → HasDerivAt g (h t) t)
    (hh : ∀ t, |t| ≤ |s| → HasDerivAt h (j t) t)
    (hb : ∀ t, |t| ≤ |s| → ‖j t‖ ≤ C) :
    ‖f s-f 0-s*g 0-(s:ℂ)^2/2*h 0‖ ≤ C*|s|^3 := by
  let F (t : ℝ) := f t-t*g 0-(t:ℂ)^2/2*h 0
  have hd (t : ℝ) (ht : |t| ≤ |s|) : HasDerivAt F (g t-g 0-t*h 0) t := by
    have hu := (hasDerivAt_id' (↑t:ℂ)).comp_ofReal
    have he := ((hf t ht).sub (hu.mul_const (g 0))).sub
      (((hu.pow 2).div_const 2).mul_const (h 0))
    convert he using 1
    norm_num
  have he (t : ℝ) (ht : |t| ≤ |s|) : ‖g t-g 0-t*h 0‖ ≤ C*|s|^2 :=
    (quadratic_error hc (fun u hu => hg u (hu.trans ht)) (fun u hu => hh u (hu.trans ht))
      (fun u hu => hb u (hu.trans ht))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) hc)
  convert increment hd he using 1
  · congr 1; simp [F]; ring
  · ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.cubic_error
