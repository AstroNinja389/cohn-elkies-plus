import StrongLocalCurve
import StrongPathPrimitive

noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central

def strip : Set ℂ := {w | |w.im| < 2}

theorem strip_domain : Path.Domain strip where
  isOpen := isOpen_lt Complex.continuous_im.abs continuous_const
  horizontal := by
    intro z hz x _
    simpa [strip] using hz
  vertical := by
    intro z hz y hy
    simp only [strip,mem_ofPred_eq,Path.xy_im,abs_lt] at *
    rcases mem_uIcc.mp hy with h | h <;> constructor <;> linarith [hz.1,hz.2,h.1,h.2]

theorem kw_im {w : ℂ} (hw : w ∈ strip) :
    |((k:ℂ)*w).im| < π/2 := by
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos k_pos]
  have hh := mul_lt_mul_of_pos_left (show |w.im| < 2 from hw) k_pos
  unfold k at *
  linarith

theorem cosh_pos {x : ℂ} (hx : |x.im| < π/2) : 0 < (Complex.cosh x).re := by
  have hh := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)
  rw [Complex.cosh,Complex.div_ofNat_re,Complex.add_re,Complex.exp_re,Complex.exp_re,
    Complex.neg_im,Real.cos_neg]
  positivity

theorem sinh_ne {x : ℂ} (hx : |x.im| < π/2) (hn : x ≠ 0) : Complex.sinh x ≠ 0 := by
  intro he
  rw [Complex.sinh,div_eq_zero_iff] at he
  have hh := sub_eq_zero.mp (he.resolve_right (by norm_num))
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  rw [Complex.exp_re,Complex.exp_re,Complex.neg_im,Real.cos_neg,Complex.neg_re] at hr
  rw [Complex.exp_im,Complex.exp_im,Complex.neg_im,Real.sin_neg,Complex.neg_re] at hi
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)
  have he' := Real.exp_injective (mul_right_cancel₀ hc.ne' hr)
  apply hn
  apply Complex.ext
  · simp only [Complex.zero_re]
    linarith
  · rw [Complex.zero_im,← Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [(abs_lt.mp hx).1,pi_pos]) (by linarith [(abs_lt.mp hx).2,pi_pos])]
    apply (mul_eq_zero.mp (show (exp x.re+exp (-x.re))*sin x.im = 0 by linarith)).resolve_left
    positivity

theorem F_nonzero {x : ℂ} (hx : |x.im| < π/2) : F x ≠ 0 := by
  by_cases hn : x = 0
  · simp [hn,F]
  have hc : Complex.cosh x ≠ 0 := fun h => by simpa [h] using cosh_pos hx
  rw [F,ite_eq_right hn]
  exact div_ne_zero (mul_ne_zero hn hc) (sinh_ne hx hn)

theorem F_diff {x : ℂ} (hx : |x.im| < π/2) : DifferentiableAt ℂ F x := by
  by_cases hn : x = 0
  · subst x
    have hh := B_zero_derivative.differentiableAt.inv (by simp)
    simpa [B,Pi.inv_def] using hh
  have he : F =ᶠ[𝓝 x] fun y => y*Complex.cosh y/Complex.sinh y := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    rw [F,ite_eq_right hy]
  exact ((((hasDerivAt_id' x).differentiableAt.mul (Complex.hasDerivAt_cosh x).differentiableAt).fun_div
    (Complex.hasDerivAt_sinh x).differentiableAt (sinh_ne hx hn))).congr_of_eventuallyEq he

theorem r_diff {w : ℂ} (hw : w ∈ strip) : DifferentiableAt ℂ r w :=
  ((F_diff (kw_im hw)).comp w ((hasDerivAt_id' w).differentiableAt.const_mul (k:ℂ))).const_mul _

theorem Z_diff {w : ℂ} (hw : w ∈ strip) : DifferentiableAt ℂ Z w := by
  have hh := (hasDerivAt_id' w).differentiableAt
  have hB := ((F_diff (kw_im hw)).inv (F_nonzero (kw_im hw))).comp w (hh.const_mul (k:ℂ))
  exact (((hh.const_mul (k:ℂ)).const_mul Complex.I).const_sub _).mul hB

end Quantitative.Central
#print axioms Quantitative.Central.strip_domain
#print axioms Quantitative.Central.r_diff
#print axioms Quantitative.Central.Z_diff
