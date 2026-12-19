import StrongVerticalMinimum

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def portion (σ c y s : ℝ) := action σ c (line y s)

theorem local_size {y s : ℝ} (hy : y ∈ levels) (hs : |s| ≤ 0.0001) :
    ‖line y s-axis 2‖ ≤ 0.0002 := by
  rw [line_eq,add_sub_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hs,level_gap hy]

variable {σ c y : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6) (hy : y ∈ levels)
include hσ hc hy

theorem portion_bounds {s : ℝ} (hs : |s| ≤ 0.0001) :
    (-0.15*s^2 ≤ (portion σ c y s).re-energy σ c y ∧
      (portion σ c y s).re-energy σ c y ≤ -0.1*s^2) ∧
    |(portion σ c y s).im-s*slopeA σ c y| ≤ 33*|s|^3 := by
  have ha (t : ℝ) (ht : |t| ≤ |s|) :=
    action_analytic hσ hc ((local_size hy (ht.trans hs)).trans_lt (by norm_num))
  have hh := cubic_error (s := s) (by norm_num : (0:ℝ) ≤ 33)
    (fun t ht => line_deriv (ha t ht).differentiableAt)
    (fun t ht => line_deriv (ha t ht).deriv.differentiableAt)
    (fun t ht => line_deriv (ha t ht).deriv.deriv.differentiableAt)
    (fun t ht => third_bound hσ hc (local_size hy (ht.trans hs)))
  rw [line_zero,show (s:ℂ)^2/2 = ↑(s^2/2:ℝ) by push_cast; rfl] at hh
  obtain ⟨hl,hm,hu⟩ := extended_real hσ hc (level_extra hy)
  have he := (Complex.abs_re_le_norm _).trans hh
  have ht := (Complex.abs_im_le_norm _).trans hh
  rw [Complex.sub_im,Complex.sub_im,Complex.sub_im,Complex.im_ofReal_mul,
    hl,sub_zero,Complex.im_ofReal_mul,hu,mul_zero,sub_zero] at ht
  refine ⟨?_,ht⟩
  rw [Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,hm,mul_zero,sub_zero,
    Complex.re_ofReal_mul,abs_le,pow_succ |s| 2,sq_abs] at he
  have h₁ := curvature hσ hc ((level_gap hy).trans (by norm_num))
  unfold portion energy
  constructor <;> linarith only [he.1,he.2,mul_le_mul_of_nonneg_left hs (sq_nonneg s),
    mul_le_mul_of_nonneg_left h₁.1 (sq_nonneg s),mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg s),
    sq_nonneg s]

theorem local_shape (hs : slopeA σ c y = 0) :
    Local (portion σ c y) (energy σ c y) 0.15 0.1 33 0.0001 := by
  refine ⟨?_,fun _ ht => (portion_bounds hσ hc hy ht).1.1,
    fun _ ht => (portion_bounds hσ hc hy ht).1.2,?_⟩
  · intro s ht
    have hh := action_analytic hσ hc ((local_size hy (abs_le.mpr ht)).trans_lt (by norm_num))
    exact (hh.continuousAt.comp (line_cont y).continuousAt).continuousWithinAt
  intro s ht
  simpa only [hs,mul_zero,sub_zero] using (portion_bounds hσ hc hy ht).2

end Quantitative.Saddle
#print axioms Quantitative.Saddle.local_shape
