import StrongCauchyPair

noncomputable section
open Real Set Filter Topology Quantitative.Central
open scoped ComplexConjugate
open Complex (I)
namespace Quantitative.Saddle

def argQ (σ : ℝ) (w : ℂ) := offset σ (dual w)
def scaledQ (σ : ℝ) (w : ℂ) := (Central.height:ℂ)*Q (argQ σ w)

theorem arg_neg {w : ℂ} {σ : ℝ} (hσ : 0 < σ) (hw : -2 ≤ w.im) : (argQ σ w).im < 0 :=
  offset_lower hσ (by rw [dual_im]; linarith)

theorem arg_parts (σ : ℝ) (w : ℂ) :
    (argQ σ w).re = -w.re/scale ∧ (argQ σ w).im = (-w.im-2)/scale-σ := by
  rw [argQ,(offset_parts σ _).1,(offset_parts σ _).2,dual_re,dual_im]
  constructor <;> ring

theorem scaled_value {w : ℂ} {σ : ℝ}
    (h : (argQ σ w).im < 0 ∨ ‖argQ σ w‖ < R) : ‖scaledQ σ w‖ ≤ 5.28e-10 := by
  have hh : 0 ≤ Central.height := by linarith [height_bounds.1]
  rw [scaledQ,norm_mul,Complex.norm_of_nonneg hh]
  refine (mul_le_mul height_bounds.2 (Q_bound (h.imp_right le_of_lt))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem scaled_diff {w : ℂ} {σ : ℝ}
    (h : (argQ σ w).im < 0 ∨ ‖argQ σ w‖ < R) : DifferentiableAt ℂ (scaledQ σ) w := by
  have hh : DifferentiableAt ℂ (argQ σ) w := by unfold argQ offset dual; fun_prop
  exact ((Q_diff (h.imp ne_of_lt (fun ht => (Complex.abs_re_le_norm _).trans_lt ht))).comp w hh).const_mul _

theorem scaled_vertical {σ : ℝ} (hσ : 0 < σ) : Vertical (scaledQ σ) := by
  constructor
  · intro w hw
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hc : Continuous (fun t => (argQ σ t).im) := by unfold argQ offset dual; fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (arg_neg hσ hw.1))] with v hv
    exact scaled_diff (.inl hv)
  intro y hy
  have h₀ : argQ σ (axis y) = -conj (argQ σ (axis y)) := by
    rw [argQ,dual_axis]
    have he (t : ℝ) : -conj (axis t) = axis t := by simp [axis]
    simpa only [he] using offset_reflect σ (axis (2-y))
  have he := Q_reflect (.inl (arg_neg hσ (axis_wall hy).1).ne)
  rw [← h₀] at he
  have hh := congrArg Complex.im he
  rw [Complex.conj_im] at hh
  rw [scaledQ,Complex.im_ofReal_mul,show (Q (argQ σ (axis y))).im = 0 by linarith,mul_zero]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.scaled_vertical
