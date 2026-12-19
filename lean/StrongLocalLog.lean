import StrongMainPositive

noncomputable section
open Real Set Metric Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem Z_origin : Z 0 = ↑(π/2:ℝ) := by simp [Z,k]; ring

theorem Z_small {v : ℂ} (hv : ‖v‖ ≤ 0.001) : ‖Z v-Z 0‖ ≤ 0.0008 := by
  let S := closedBall (0:ℂ) 0.001
  have he (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ 0.005 :=
    le_trans (by simpa [S] using hz : ‖z‖ ≤ 0.001) (by norm_num)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := Z) (fun z hz => (Z_deriv (he z hz)).differentiableAt)
    (fun z hz => Z_deriv_bound (he z hz)) (convex_closedBall (0:ℂ) 0.001)
    (x := 0) (y := v) (by norm_num [S]) (by simpa [S] using hv)
  rw [sub_zero] at hh
  linarith

theorem Z_large {v : ℂ} (hv : ‖v‖ ≤ 0.001) : 1.5 ≤ ‖Z v‖ := by
  have hh := norm_sub_norm_le (Z 0) (Z v)
  rw [norm_sub_rev,Z_origin,Complex.norm_of_nonneg (by positivity)] at hh
  have ht := Z_small hv
  rw [Z_origin] at ht
  linarith [pi_gt_d6]

theorem dZ_small {v : ℂ} (hv : ‖v‖ ≤ 0.001) : ‖deriv Z v + I*(π/4:ℝ)‖ ≤ 0.0007 := by
  have h₁ := norm_sub_norm_le (deriv Z v+I*(π/4:ℝ)) (-((↑(π^3/48:ℝ):ℂ)*v))
  rw [norm_neg,norm_mul,Complex.norm_of_nonneg (by positivity),sub_neg_eq_add] at h₁
  have hh : π^3/48 ≤ 0.65 := by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 3]
  linarith only [h₁,Z_expansion (hv.trans (by norm_num)),
    mul_le_mul hh hv (norm_nonneg _) (by norm_num),pow_le_pow_left₀ (norm_nonneg _) hv 2]

theorem log_small {v : ℂ} (hv : ‖v‖ ≤ 0.001) : ‖deriv Z v/Z v+I/2‖ ≤ 0.001 := by
  have hn := Z_large hv
  have he : deriv Z v/Z v+I/2 = ((deriv Z v+I*(π/4:ℝ))+I/2*(Z v-Z 0))/Z v := by
    have hz := norm_pos_iff.mp (by linarith : 0 < ‖Z v‖)
    rw [Z_origin]
    push_cast
    field_simp
    ring
  rw [he,norm_div,div_le_iff₀ (by linarith : 0 < ‖Z v‖)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat]
  linarith only [Z_small hv,dZ_small hv,hn]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.log_small
