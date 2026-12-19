import StrongLocalPhase

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def extraDepths := Icc (1.9999:ℝ) 2.0001

theorem axis_distance (y : ℝ) : ‖axis y-axis 2‖ = |y-2| := by
  rw [axis,axis,← mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem extra_near {y : ℝ} (hy : y ∈ extraDepths) : ‖axis y-axis 2‖ < 0.001 := by
  rw [axis_distance,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

theorem continue_axis {f : ℂ → ℂ} (p : ℂ →L[ℝ] ℝ)
    (hf : ∀ y ∈ extraDepths, AnalyticAt ℂ f (axis y))
    (hr : ∀ y ∈ Icc (0:ℝ) 2, p (f (axis y)) = 0)
    {y : ℝ} (hy : y ∈ extraDepths) : p (f (axis y)) = 0 := by
  have hh : AnalyticOnNhd ℝ (fun t => p (f (axis t))) extraDepths := by
    intro t ht
    have ha : AnalyticAt ℝ axis t :=
      ((-I) • Complex.ofRealCLM).analyticAt t
    exact (p.analyticAt _).comp (((hf _ ht).restrictScalars (𝕜 := ℝ)).comp ha)
  have he : (fun t => p (f (axis t))) =ᶠ[𝓝 (1.99995:ℝ)] (fun _ => 0) :=
    by
      filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ) < 1.99995)
        (by norm_num : (1.99995:ℝ) < 2)] with t ht
      exact hr _ ht
  exact hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (by norm_num [extraDepths] : (1.99995:ℝ) ∈ extraDepths) he hy

theorem extended_real {σ c y : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6) (hy : y ∈ extraDepths) :
    (action σ c (axis y)).im = 0 ∧ (deriv (action σ c) (axis y)).re = 0 ∧
      (deriv (deriv (action σ c)) (axis y)).im = 0 := by
  have ha (t : ℝ) (ht : t ∈ extraDepths) := action_analytic hσ hc (extra_near ht)
  have hh := action_vertical hσ c
  exact ⟨continue_axis Complex.imCLM ha hh.real hy,
    continue_axis (f := deriv (action σ c)) Complex.reCLM (fun t ht => (ha t ht).deriv)
      (fun _ ht => hh.first ht) hy,
    continue_axis (f := deriv (deriv (action σ c))) Complex.imCLM
      (fun t ht => (ha t ht).deriv.deriv) (fun _ ht => hh.second ht) hy⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.extended_real
