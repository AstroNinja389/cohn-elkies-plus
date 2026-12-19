import StrongLineEstimate

noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Central

def rest (a : ℝ) (f : ℝ → ℂ) (s : ℝ) :=
  f s - (Ioc (-a) a).indicator f s - (Ioc 4.3 5.3).indicator f s -
    (Ioc (-5.3) (-4.3)).indicator f s

theorem rest_estimate {a s : ℝ} (_ha : 0 ≤ a) (hu : a < 4.3)
    {f : ℝ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hf : a ≤ |s| → (|s| ≤ 4.3 ∨ 5.3 ≤ |s|) → ‖f s‖ ≤ B) :
    ‖rest a f s‖ ≤ B := by
  unfold rest
  by_cases hc : s ∈ Ioc (-a) a
  · rw [indicator_of_mem hc,indicator_of_notMem (show s ∉ Ioc 4.3 5.3 by
      intro h; linarith [hc.2,h.1]),indicator_of_notMem (show s ∉ Ioc (-5.3) (-4.3) by
      intro h; linarith [hc.1,h.2])]
    simpa
  rw [indicator_of_notMem hc]
  by_cases hp : s ∈ Ioc 4.3 5.3
  · rw [indicator_of_mem hp,indicator_of_notMem (show s ∉ Ioc (-5.3) (-4.3) by
      intro h; linarith [hp.1,h.2])]
    simpa
  rw [indicator_of_notMem hp]
  by_cases hn : s ∈ Ioc (-5.3) (-4.3)
  · rw [indicator_of_mem hn]
    simpa
  rw [indicator_of_notMem hn,sub_zero,sub_zero,sub_zero]
  simp only [mem_Ioc,not_and] at hc hp hn
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hf
    refine hf (by by_contra! hh; linarith [hc (by linarith)]) ?_
    exact (le_or_gt s 4.3).imp_right (fun hs => le_of_not_ge (hp hs))
  rw [abs_of_nonpos h] at hf
  refine hf (by by_contra! hh; linarith [hc (by linarith)]) ?_
  by_contra! hh
  linarith [hn (by linarith [hh.2]),hh.1]

theorem split_three {f : ℝ → ℂ} (hi : Integrable f) {a : ℝ} (ha : 0 ≤ a) :
    (∫ s, f s) = (∫ s, rest a f s) + (∫ s in (-a)..a, f s) +
      (∫ s in 4.3..5.3, f s) + (∫ s in (-5.3)..(-4.3), f s) := by
  have hc := hi.indicator (measurableSet_Ioc (a := -a) (b := a))
  have hp := hi.indicator (measurableSet_Ioc (a := (4.3:ℝ)) (b := 5.3))
  have hn := hi.indicator (measurableSet_Ioc (a := (-5.3:ℝ)) (b := -4.3))
  unfold rest
  have h₁ := integral_sub ((hi.sub hc).sub hp) hn
  have h₂ := integral_sub (hi.sub hc) hp
  simp only [Pi.sub_apply] at h₁ h₂
  rw [h₁,h₂,integral_sub hi hc,
    intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_of_le (by norm_num : (4.3:ℝ) ≤ 5.3),
    intervalIntegral.integral_of_le (by norm_num : (-5.3:ℝ) ≤ -4.3)]
  simp only [integral_indicator measurableSet_Ioc]
  abel

end Quantitative.Central
#print axioms Quantitative.Central.rest_estimate
#print axioms Quantitative.Central.split_three
