import StrongInvolution

noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

theorem fixed_mem : -I ∈ overlap := by norm_num [overlap]

theorem fixed_Z : Z (-I) = 1 := by
  have hh := Z_dual fixed_mem
  rw [dual_fixed] at hh
  have hn := Z_ne (overlap_strip fixed_mem)
  have he : Z (-I) * Z (-I) = 1 := by
    conv_lhs => lhs; rw [hh]
    exact inv_mul_cancel₀ hn
  have hp : Z (-I) + 1 ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hz
    linarith [Z_pos (overlap_strip fixed_mem)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Z (-I)-1)*(Z (-I)+1) = 0 by
    linear_combination he)).resolve_right hp)

theorem Z_dual_derivative {w : ℂ} (hw : w ∈ overlap) :
    deriv Z (dual w) * (-1) = -(deriv Z w) / Z w^2 := by
  have hd := ((Z_diff (overlap_strip (overlap_dual hw))).hasDerivAt).comp w (dual_deriv w)
  have hi := (Z_diff (overlap_strip hw)).hasDerivAt.inv (Z_ne (overlap_strip hw))
  apply hd.unique
  exact hi.congr_of_eventuallyEq (by
    filter_upwards [overlap_open.mem_nhds hw] with z hz using Z_dual hz)

def defect (w : ℂ) := H (dual w) - H w + Complex.log (Z w)

theorem defect_derivative {w : ℂ} (hw : w ∈ overlap) : HasDerivAt defect 0 w := by
  have h := overlap_strip hw
  have h' := overlap_strip (overlap_dual hw)
  have hs : Z w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (Z_pos h))
  have hd := (((H_deriv h').comp w (dual_deriv w)).sub (H_deriv h)).add
    ((Z_diff h).hasDerivAt.clog hs)
  rw [mul_assoc (r (dual w)),Z_dual_derivative hw] at hd
  have he : r (dual w) / Z w + r w * Z w = 1 := by
    rw [div_eq_mul_inv,← Z_dual hw,rZ h',rZ h,dual]
    linear_combination Complex.I_sq
  have hn := Z_ne h
  have hc : r (dual w)*(-(deriv Z w)/Z w^2) - r w*deriv Z w + deriv Z w/Z w = 0 := by
    field_simp at he ⊢
    linear_combination -deriv Z w * he
  rw [hc] at hd
  exact hd

theorem H_dual {w : ℂ} (hw : w ∈ overlap) :
    H (dual w) = H w - Complex.log (Z w) := by
  have he : defect w = defect (-I) :=
    overlap_open.is_const_of_deriv_eq_zero overlap_convex.isPreconnected
      (fun z hz => (defect_derivative hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (defect_derivative hz).deriv) hw fixed_mem
  rw [defect,defect,dual_fixed,fixed_Z,Complex.log_one,sub_self,add_zero] at he
  linear_combination he

end Quantitative.Central
#print axioms Quantitative.Central.fixed_Z
#print axioms Quantitative.Central.Z_dual_derivative
#print axioms Quantitative.Central.H_dual
