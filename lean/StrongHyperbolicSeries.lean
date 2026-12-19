import StrongCentralScale

/-! Local estimates with no appeal to partial fractions. -/
noncomputable section
namespace Quantitative.Central

def expError (x : ℂ) :=
  Complex.exp x - (1+x+x^2/2+x^3/6+x^4/24)

theorem series_error {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖expError x‖ ≤ ‖x‖^5/100 := by
  have hh := Complex.exp_bound hx (show 0 < 5 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  unfold expError
  convert hh using 1
  ring_nf

theorem hyperbolic_error {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.sinh x - x - x^3/6‖ ≤ ‖x‖^5/100 ∧
    ‖Complex.cosh x - 1 - x^2/2 - x^4/24‖ ≤ ‖x‖^5/100 := by
  have h₁ := series_error hx
  have h₂ := series_error (x := -x) (by rwa [norm_neg])
  rw [norm_neg] at h₂
  constructor
  · rw [show Complex.sinh x-x-x^3/6=(expError x-expError (-x))/2 by
          unfold Complex.sinh expError; ring,norm_div,Complex.norm_ofNat]
    linarith only [norm_sub_le (expError x) (expError (-x)),h₁,h₂]
  · rw [show Complex.cosh x-1-x^2/2-x^4/24=(expError x+expError (-x))/2 by
          unfold Complex.cosh expError; ring,norm_div,Complex.norm_ofNat]
    linarith only [norm_add_le (expError x) (expError (-x)),h₁,h₂]

theorem sinh_close {x : ℂ} (hx : ‖x‖ ≤ 0.004) :
    ‖Complex.sinh x-x‖ ≤ 0.17*‖x‖^3 := by
  have he := (hyperbolic_error (show ‖x‖ ≤ 1 by linarith)).1
  have hh := norm_sub_norm_le (Complex.sinh x-x) (x^3/6)
  rw [norm_div,norm_pow,Complex.norm_ofNat] at hh
  linarith only [he,hh,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (pow_nonneg (norm_nonneg x) 3),
    show 0 ≤ ‖x‖^3 by positivity]

theorem sinh_lower {x : ℂ} (hx : ‖x‖ ≤ 0.004) :
    0.99*‖x‖ ≤ ‖Complex.sinh x‖ := by
  have hh := norm_sub_norm_le x (Complex.sinh x)
  rw [norm_sub_rev] at hh
  linarith only [hh,sinh_close hx,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg x),norm_nonneg x]

theorem cosh_lower {x : ℂ} (hx : ‖x‖ ≤ 0.004) : 0.99 ≤ ‖Complex.cosh x‖ := by
  have he := (hyperbolic_error (show ‖x‖ ≤ 1 by linarith)).2
  have h₁ := norm_sub_norm_le (Complex.cosh x-1-x^2/2) (x^4/24)
  have h₂ := norm_sub_norm_le (Complex.cosh x-1) (x^2/2)
  have h₃ := norm_sub_norm_le (1:ℂ) (Complex.cosh x)
  rw [norm_one,norm_sub_rev] at h₃
  rw [norm_div,norm_pow,Complex.norm_ofNat] at h₁ h₂
  linarith only [he,h₁,h₂,h₃,pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hx 4,pow_le_pow_left₀ (norm_nonneg _) hx 5]

end Quantitative.Central
#print axioms Quantitative.Central.hyperbolic_error
#print axioms Quantitative.Central.sinh_lower
#print axioms Quantitative.Central.cosh_lower
