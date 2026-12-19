import StrongCutAvoidance

/-! The two real cuts are carried onto the negative real ray.
The phase is chosen with argument in (0,2π). -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

def α : ℝ := 0.55
def A : ℝ := (1-α^2)*R^2/3
def ratio (v : ℂ) : ℂ := (R+v)/(R-v)
def W (v : ℂ) : ℂ := Complex.exp (↑(α*π)*I) * ratio v ^ (α:ℂ)
def zeta (v : ℂ) : ℂ :=
  if v = R then ↑(α*R) else ↑(α*R)*(W v+1)/(W v-1)

theorem α_pos : 0 < α := by norm_num [α]

theorem ratio_re (v : ℂ) :
    (ratio v).re = (R^2-‖v‖^2)/Complex.normSq (R-v) := by
  simp only [ratio,Complex.div_re,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem ratio_im (v : ℂ) :
    (ratio v).im = (2*R*v.im)/Complex.normSq (R-v) := by
  simp only [ratio,Complex.div_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem ratio_domain {v : ℂ} (h : v.im ≠ 0 ∨ |v.re| < R) :
    (R:ℂ)-v ≠ 0 ∧ ratio v ∈ Complex.slitPlane := by
  have hn : (R:ℂ)-v ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    simp [abs_of_pos R_pos] at h)
  refine ⟨hn,Complex.mem_slitPlane_iff.mpr ?_⟩
  by_cases hy : v.im = 0
  · have hh := h.resolve_left (not_not.mpr hy)
    left
    rw [ratio_re,Complex.sq_norm,Complex.normSq_apply,hy]
    refine div_pos ?_ (Complex.normSq_pos.mpr hn)
    nlinarith [sq_lt_sq.mpr (hh.trans_le (le_abs_self R))]
  right
  rw [ratio_im]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero R_pos.ne') hy)
    (Complex.normSq_pos.mpr hn).ne'

theorem W_exp {v : ℂ} (h : ratio v ≠ 0) :
    W v = Complex.exp (Complex.log (ratio v) * α + ↑(α*π)*I) := by
  rw [W,Complex.cpow_def_of_ne_zero h,mul_comm,Complex.exp_add]

theorem W_ne (v : ℂ) : W v ≠ 1 := by
  by_cases he : ratio v = 0
  · have ha : (α:ℂ) ≠ 0 := by exact_mod_cast α_pos.ne'
    simp [W,he,Complex.zero_cpow ha]
  rw [W_exp he,Ne,Complex.exp_eq_one_iff]
  rintro ⟨n,hn⟩
  have hi := congrArg Complex.im hn
  norm_num [Complex.mul_re,Complex.mul_im] at hi
  rw [Complex.log_im] at hi
  unfold α at hi
  rcases le_or_gt n 0 with h | h
  · have h' : (n:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [Complex.neg_pi_lt_arg (ratio v),Real.pi_pos]
  have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [Complex.arg_le_pi (ratio v),Real.pi_pos]

theorem zeta_diff {v : ℂ} (h : v.im ≠ 0 ∨ |v.re| < R) : DifferentiableAt ℂ zeta v := by
  obtain ⟨hn,hs⟩ := ratio_domain h
  have hd : DifferentiableAt ℂ ratio v := by
    unfold ratio
    apply DifferentiableAt.fun_div
    · fun_prop
    · fun_prop
    exact hn
  have hw : DifferentiableAt ℂ W v := by
    unfold W
    exact (hd.cpow_const hs).const_mul _
  have hd' : DifferentiableAt ℂ (fun x => ↑(α*R)*(W x+1)/(W x-1)) v := by
    apply DifferentiableAt.fun_div
    · exact (hw.add_const 1).const_mul _
    · exact hw.sub_const 1
    exact sub_ne_zero.mpr (W_ne v)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (sub_ne_zero.mp hn).symm] with x hx
  simp only [zeta,ite_eq_right hx]

end Quantitative.Central
#print axioms Quantitative.Central.zeta_diff
