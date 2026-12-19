import StrongScaledDisk

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

variable {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ Icc (0:ℝ) 2)
include hσ hy

theorem scaled_slope : ‖deriv (scaledQ σ) (axis y)‖ ≤ 5.87e-7 := by
  refine (scaled_disk hσ hy (z := axis y) (by simp; norm_num)).first.trans ?_
  norm_num

omit hy in
theorem scaled_short_slope (hu : y ≤ 1) : ‖deriv (scaledQ σ) (axis y)‖ ≤ 5.28e-10 := by
  simpa using (scaled_deep hσ (z := axis y) (by rw [axis_im]; linarith)).first

theorem scaled_small (s : ℝ) :
    |(scaledQ σ (line y s)).re-(scaledQ σ (axis y)).re| ≤ 1.056e-9 := by
  have hh (w : ℂ) (hw : w ∈ wall) : |(scaledQ σ w).re| ≤ 5.28e-10 :=
    (Complex.abs_re_le_norm _).trans (scaled_value (.inl (arg_neg hσ hw.1)))
  exact (abs_sub _ _).trans ((add_le_add (hh _ (line_wall hy s)) (hh _ (axis_wall hy))).trans
    (by norm_num))

theorem scaled_change (s : ℝ) :
    |(scaledQ σ (line y s)).re-(scaledQ σ (axis y)).re| ≤ 0.0043*s^2 := by
  rcases le_total |s| 0.0005 with hs | hs
  · apply variation (scaled_vertical hσ) hy (by norm_num)
    intro t ht
    have hh : ‖line y t-axis y‖ ≤ 0.0005 := by
      rw [line_eq,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs]
      exact ht.trans hs
    exact (scaled_disk hσ hy hh).second.trans (by norm_num)
  refine (scaled_small hσ hy s).trans ?_
  have he := pow_le_pow_left₀ (by norm_num) hs 2
  rw [sq_abs] at he
  linarith

theorem scaled_short_change (hu : y ≤ 1) (s : ℝ) :
    |(scaledQ σ (line y s)).re-(scaledQ σ (axis y)).re| ≤ 1.056e-9*s^2 := by
  apply variation (scaled_vertical hσ) hy (by norm_num)
  intro t _
  have hh : -1 ≤ (line y t).im := by
    rw [line_eq,Complex.add_im,Complex.ofReal_im,axis_im]
    linarith
  exact (scaled_deep hσ hh).second.trans (by norm_num)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.scaled_change
#print axioms Quantitative.Saddle.scaled_short_change
#print axioms Quantitative.Saddle.scaled_slope
