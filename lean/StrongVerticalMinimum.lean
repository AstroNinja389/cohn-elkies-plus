import StrongLocalCurvature
import StrongExtendedReal

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def levels := Icc (1.999999:ℝ) 2.000001

theorem level_two : (2:ℝ) ∈ levels := by norm_num [levels]

theorem level_extra {y : ℝ} (hy : y ∈ levels) : y ∈ extraDepths :=
  ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem level_gap {y : ℝ} (hy : y ∈ levels) : ‖axis y-axis 2‖ ≤ 1e-6 := by
  rw [axis_distance,abs_le]
  constructor <;> linarith [hy.1,hy.2]

def energy (σ c y : ℝ) := (action σ c (axis y)).re
def slopeA (σ c y : ℝ) := (deriv (action σ c) (axis y)).im
def secondA (σ c y : ℝ) := -(deriv (deriv (action σ c)) (axis y)).re

variable {σ c : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6)
include hσ hc

theorem energy_d {y : ℝ} (hy : y ∈ levels) :
    HasDerivAt (energy σ c) (slopeA σ c y) y :=
  axis_diff (action_analytic hσ hc (extra_near (level_extra hy))).differentiableAt.hasDerivAt

theorem slope_d {y : ℝ} (hy : y ∈ levels) :
    HasDerivAt (slopeA σ c) (secondA σ c y) y := by
  have hh := axis_diff (((action_analytic hσ hc (extra_near (level_extra hy))).deriv
    ).differentiableAt.hasDerivAt.const_mul (-I))
  simpa only [secondA,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,
    Complex.neg_im,Complex.I_mul_im] using! hh

theorem slope_rise {x y : ℝ} (hx : x ∈ levels) (hy : y ∈ levels) (h : x ≤ y) :
    0.2*(y-x) ≤ slopeA σ c y-slopeA σ c x := by
  rcases h.eq_or_lt with he | he
  · rw [he]; simp
  have hs : Icc x y ⊆ levels := Icc_subset_Icc hx.1 hy.2
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (slopeA σ c) (secondA σ c) he
    (fun _ hz => (slope_d hσ hc (hs hz)).continuousAt.continuousWithinAt)
    (fun _ hz => slope_d hσ hc (hs (Ioo_subset_Icc_self hz)))
  rw [eq_div_iff (sub_pos.mpr he).ne'] at heq
  have ht' := level_gap (hs (Ioo_subset_Icc_self ht))
  have hl := (curvature hσ hc (ht'.trans (by norm_num))).2
  exact (mul_le_mul_of_nonneg_right (show 0.2 ≤ secondA σ c t by unfold secondA; linarith)
    (sub_nonneg.mpr h)).trans_eq heq

theorem saddle_exists (hs : |slopeA σ c 2| ≤ 1.6e-7) :
    ∃ y ∈ levels, slopeA σ c y = 0 := by
  have hl : (1.999999:ℝ) ∈ levels := by norm_num [levels]
  have hr : (2.000001:ℝ) ∈ levels := by norm_num [levels]
  apply intermediate_value_Icc (by norm_num : (1.999999:ℝ) ≤ 2.000001)
    (show ContinuousOn (slopeA σ c) levels from
      fun _ hy => (slope_d hσ hc hy).continuousAt.continuousWithinAt)
  exact ⟨by linarith [(abs_le.mp hs).2,slope_rise hσ hc hl level_two (by norm_num)],
    by linarith [(abs_le.mp hs).1,slope_rise hσ hc level_two hr (by norm_num)]⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.saddle_exists
