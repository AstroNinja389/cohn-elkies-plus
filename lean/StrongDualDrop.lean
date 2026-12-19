import StrongMainDual

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def rate (σ c y s : ℝ) := (horizontal (fullH+mainDual σ) c y s).re

theorem rate_bound {σ y c B : ℝ} (hy : y ∈ Icc (0:ℝ) 2)
    (hc : c-axisR y ≤ B) (hb : 0 ≤ B) (s : ℝ) :
    rate σ c y s-rate σ c y 0 ≤ -γ*s^2 +
      (1.58*B-0.008*y)*min (s^2) 1 +
      ((dualU (line y s)).re-(dualU (axis y)).re) +
      ((scaledQ σ (line y s)).re-(scaledQ σ (axis y)).re) := by
  have hh := mul_le_mul hc (Z_loss hy s) (sub_nonneg.mpr (Z_max hy s)) hb
  rw [rate,rate,perturbation,dual_split]
  simp only [Pi.add_apply,Complex.add_re]
  linarith only [global_drop hy s,hh,quad_change σ y s]

theorem rate_short {σ y c : ℝ} (hσ : 0 < σ) (hy : y ∈ depths)
    (hu : y ≤ 1) (hc : c-axisR y ≤ 7.1e-7) (s : ℝ) :
    rate σ c y s-rate σ c y 0 ≤ -γ*s^2-1e-6*min (s^2) 1 := by
  have hx := depth_mem hy
  have hh := rate_bound (σ := σ) hx hc (by norm_num) s
  rcases le_total |s| 1 with h | h
  · rw [min_eq_left (by simpa using pow_le_pow_left₀ (abs_nonneg s) h 2 : s^2 ≤ 1)] at hh ⊢
    linarith only [hh,(abs_le.mp (dual_change hx h)).2,
      (abs_le.mp (scaled_short_change hσ hx hu s)).2,
      mul_le_mul_of_nonneg_right hy.1 (sq_nonneg s),sq_nonneg s]
  rw [min_eq_right (by nlinarith [sq_abs s] : 1 ≤ s^2)] at hh ⊢
  linarith only [hh,(dual_outer hy s).2 hu,(abs_le.mp (scaled_small hσ hx s)).2,hy.1]

theorem rate_deep {σ y c : ℝ} (hσ : 0 < σ) (hy : y ∈ depths)
    (hu : 1 ≤ y) (hc : c-axisR y ≤ 5e-6) (s : ℝ) :
    rate σ c y s-rate σ c y 0 ≤ -γ*s^2-0.0016*min (s^2) 1 := by
  have hx := depth_mem hy
  have hh := rate_bound (σ := σ) hx hc (by norm_num) s
  rcases le_total |s| 1 with h | h
  · rw [min_eq_left (by simpa using pow_le_pow_left₀ (abs_nonneg s) h 2 : s^2 ≤ 1)] at hh ⊢
    linarith only [hh,(abs_le.mp (dual_change hx h)).2,
      (abs_le.mp (scaled_change hσ hx s)).2,
      mul_le_mul_of_nonneg_right hu (sq_nonneg s),sq_nonneg s]
  rw [min_eq_right (by nlinarith [sq_abs s] : 1 ≤ s^2)] at hh ⊢
  linarith only [hh,(dual_outer hy s).1,(abs_le.mp (scaled_small hσ hx s)).2,hu]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.rate_short
#print axioms Quantitative.Saddle.rate_deep
