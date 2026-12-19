import StrongKernelDerivative

noncomputable section
open Real Set Filter Topology MeasureTheory
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central.Kernel

def avg (f : ℂ → ℂ) (w : ℂ) := ↑(mass/(b-a))*(∫ t in a..b, both f w t)
def U := avg k

theorem k_cont (z : ℂ) (h : admissible z) : ContinuousAt k z :=
  (k_deriv h).continuousAt

theorem continuous_pair {w : ℂ} {t : ℝ} (h : admissible (shift w t) ∧ admissible (shift w (-t))) :
    ContinuousAt (both k w) t :=
  (both_cont k_cont h).comp (f := fun x => (w,x)) (by fun_prop)

theorem U_deriv {w : ℂ} (hw : regular w) : HasDerivAt U (avg D w) w := by
  apply HasDerivAt.const_mul
  apply interval_derivative
  · rw [uIcc_of_le ab.le]
    intro t ht
    let x (p : ℂ × ℝ) := shift p.1 p.2
    let y (p : ℂ × ℝ) := shift p.1 (-p.2)
    have hx : Continuous x := by unfold x shift; fun_prop
    have hy : Continuous y := by unfold y shift; fun_prop
    have hh := hw t ht
    filter_upwards [(hx.continuousAt (x := (w,t))).eventually (adm_open.eventually_mem hh.1),
      (hy.continuousAt (x := (w,t))).eventually (adm_open.eventually_mem hh.2)] with p hp hq
    exact ⟨both_deriv ⟨hp,hq⟩,continuous_pair ⟨hp,hq⟩⟩
  rw [uIcc_of_le ab.le]
  exact fun t ht => both_cont (fun _ => D_cont) (hw t ht)

theorem k_integral {w : ℂ} (hw : regular w) : IntervalIntegrable (both k w) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ab.le]
  exact fun t ht => (continuous_pair (hw t ht)).continuousWithinAt

theorem U_re {w : ℂ} (hw : regular w) :
    (U w).re = mass/(b-a)*(∫ t in a..b, (both k w t).re) := by
  rw [U,avg,Complex.re_ofReal_mul]
  exact congrArg (fun x => mass/(b-a)*x)
    (Complex.reCLM.intervalIntegral_comp_comm (k_integral hw)).symm

theorem re_int {w : ℂ} (hw : regular w) :
    IntervalIntegrable (fun t => (both k w t).re) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ab.le]
  exact fun t ht => (Complex.continuous_re.continuousAt.comp
    (continuous_pair (hw t ht))).continuousWithinAt

theorem U_le {w : ℂ} (hw : regular w) {C : ℝ}
    (h : ∀ t ∈ Icc a b, (both k w t).re ≤ C) : (U w).re ≤ mass*C := by
  have hp := sub_pos.mpr ab
  have hi := intervalIntegral.integral_mono_on ab.le
    (re_int hw) intervalIntegrable_const h
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  rw [U_re hw]
  refine (mul_le_mul_of_nonneg_left hi (div_pos mass_pos hp).le).trans_eq ?_
  field_simp

theorem U_ge {w : ℂ} (hw : regular w) {C : ℝ}
    (h : ∀ t ∈ Icc a b, C ≤ (both k w t).re) : mass*C ≤ (U w).re := by
  have hp := sub_pos.mpr ab
  have hi := intervalIntegral.integral_mono_on ab.le intervalIntegrable_const
    (re_int hw) h
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  rw [U_re hw]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (div_pos mass_pos hp).le)
  field_simp

theorem U_reflect (w : ℂ) : U (-conj w) = conj (U w) := by
  have he (t : ℝ) : shift (-conj w) t = -conj (shift w (-t)) := by
    simp [shift]
    ring
  have hh : both k (-conj w) = fun t => conj (both k w t) := by
    funext t
    rw [both,both,he,he,k_reflect,k_reflect,neg_neg,map_add,add_comm]
  unfold U avg
  rw [hh,map_mul,Complex.conj_ofReal,intervalIntegral.integral_of_le ab.le,
    intervalIntegral.integral_of_le ab.le,integral_conj]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_deriv
#print axioms Quantitative.Central.Kernel.U_reflect
