import StrongMainPositive

noncomputable section
open Real Set Filter MeasureTheory Quantitative.Central
namespace Quantitative.Saddle

def width : ℝ := 0.0001

def core (d : ℕ) (f : ℝ → ℂ) := ∫ s in (-width)..width, wave d f s

theorem core_error :
    ∀ᶠ d : ℕ in atTop, ∀ (f : ℝ → ℂ) (A : ℝ),
      Integrable (wave d f) →
      (∀ s, width ≤ |s| → (f s).re ≤ A-2e-11-γ*s^2) →
      ‖(∫ s, wave d f s)-core d f‖ ≤ exp ((d/2:ℝ)*(A-1e-11)) := by
  obtain ⟨n,hn⟩ := absorbed_integral γ_pos (by norm_num : (0:ℝ) < 1e-11)
  filter_upwards [eventually_ge_atTop n] with d hd
  intro f A hf hh
  let S := Ioc (-width) width
  have he (s : ℝ) : ‖wave d f s-S.indicator (wave d f) s‖ ≤ exp ((d/2:ℝ)*(A-2e-11-γ*s^2)) := by
    by_cases h : s ∈ S
    · rw [indicator_of_mem h,sub_self,norm_zero]
      exact (exp_pos _).le
    have hu : width ≤ |s| := by
      by_contra! h'
      exact h (Ioo_subset_Ioc_self (abs_lt.mp h'))
    rw [indicator_of_notMem h,sub_zero,wave_abs,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hh s hu) (by positivity)
  have ht := hn d hd (A-2e-11) _ he
  rw [integral_sub hf (hf.indicator measurableSet_Ioc),integral_indicator measurableSet_Ioc,
    show A-2e-11+1e-11 = A-1e-11 by ring] at ht
  rw [core,intervalIntegral.integral_of_le (by norm_num [width] : -width ≤ width)]
  exact ht

end Quantitative.Saddle
#print axioms Quantitative.Saddle.core_error
