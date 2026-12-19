import StrongVerticalJoins
import StrongCutIntegral

noncomputable section
open Real Set Filter MeasureTheory Quantitative.Central
namespace Quantitative.Saddle

def signal (d : ℕ) (σ c : ℝ) (w : ℂ) := Complex.exp (↑(d/2:ℝ)*action σ c w)

variable {σ c y : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6) (hy : y ∈ levels)
    (hs : slopeA σ c y = 0) (hb : |slopeA σ c 2| ≤ 1.6e-7)
include hσ hc hy

theorem small_rectangle (d : ℕ) :
    core d (portion σ c y) - core d (portion σ c 2) +
      Path.vert (signal d σ c) width (-y) (-2) -
      Path.vert (signal d σ c) (-width) (-y) (-2) = 0 := by
  let a := Path.xy (-width) (-y)
  let b := Path.xy width (-2)
  have hd : DifferentiableOn ℂ (signal d σ c) (Complex.Rectangle a b) := by
    intro w hw
    have hu := hw.1
    have hv := hw.2
    simp only [a,b,Path.xy_re,Path.xy_im,uIcc_of_le
      (show -width ≤ width by norm_num [width])] at hu hv
    have ht := (join_level hy hv).1
    have he := local_size ht (show |w.re| ≤ 0.0001 from abs_le.mpr hu)
    rw [at_depth (y := -w.im) (by simp : w.im = - -w.im)] at he
    have hh := action_analytic hσ hc (he.trans_lt (by norm_num))
    exact (hh.differentiableAt.const_mul (↑(d/2:ℝ):ℂ)).cexp.differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ a b hd
  simp only [a,b,Path.xy_re,Path.xy_im] at he
  exact he

include hs hb

theorem small_join (d : ℕ) {s : ℝ} (hx : |s| = width) :
    ‖Path.vert (signal d σ c) s (-y) (-2)‖ ≤ exp ((d/2:ℝ)*(energy σ c y-1e-11)) := by
  rw [Path.vert,norm_mul,Complex.norm_I,one_mul]
  have he : |(-2:ℝ)- -y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := exp ((d/2:ℝ)*(energy σ c y-1e-11))) ?_).trans
    (mul_le_of_le_one_right (exp_pos _).le he)
  intro t ht
  rw [signal,Complex.norm_exp,Complex.re_ofReal_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (join_rate hσ hc hy hs (uIoc_subset_uIcc ht) hx hb)
    (by positivity)

theorem shift_core (d : ℕ) :
    (core d (portion σ c y)).re ≤ (core d (portion σ c 2)).re +
      2*exp ((d/2:ℝ)*(energy σ c y-1e-11)) := by
  have hh := congrArg Complex.re (small_rectangle hσ hc hy d)
  rw [Complex.sub_re,Complex.add_re,Complex.sub_re,Complex.zero_re] at hh
  have he (s : ℝ) (hu : |s| = width) := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (small_join hσ hc hy hs hb d hu))
  linarith only [hh,(he width (by norm_num [width])).1,(he (-width) (by norm_num [width])).2]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.shift_core
