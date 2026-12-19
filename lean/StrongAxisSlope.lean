import StrongAxisTrig
import StrongAxisFormula

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

theorem dz_formula {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) : dz y = -ratioSlope y*z y := by
  have hp := hy.1
  have hu := sub_pos.mpr hy.2
  have ht := mul_pos k_pos hp
  have hh : k*y < π/2 := by unfold k; nlinarith [pi_pos]
  have hc := cos_pos_of_mem_Ioo (x := k*y) ⟨by linarith,hh⟩
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hi := hasDerivAt_id' y
  have hf := ((hi.const_sub 2).fun_div hi hp.ne').mul
    ((hasDerivAt_tan hc.ne').comp y (hi.const_mul k))
  have hg := hf.congr_of_eventuallyEq (f₁ := z)
    ((isOpen_Ioo.eventually_mem hy).mono fun _ hx => z_tan hx)
  rw [(z_diff (Ioo_subset_Icc_self hy)).unique hg,z_tan hy,ratioSlope,
    sin_two_mul]
  simp only [Function.comp_apply,tan_eq_sin_div_cos]
  rw [mul_comm k y] at hs hc ⊢
  field_simp [hc.ne',hs.ne']
  ring

theorem z_decreasing : AntitoneOn z (Icc 0 2) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 2) z_cont
  · exact fun _ hx => (z_diff (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro y hy
  rw [interior_Icc] at hy
  have hz := Ioo_subset_Icc_self hy
  rw [(z_diff hz).deriv,dz_formula hy]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (le_trans (by norm_num) (ratio_bound hy.1 hy.2))) (z_pos hz).le

theorem dz_bound {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : dz y ≤ -0.15 := by
  have hh := dz_cont.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := (-0.15:ℝ)))
  have ht : Ioo (0:ℝ) 2 ⊆ Icc (0:ℝ) 2 ∩ dz ⁻¹' Iic (-0.15) := by
    intro x hx
    have hz := Ioo_subset_Icc_self hx
    refine ⟨hz,?_⟩
    change dz x ≤ -0.15
    have hl := z_decreasing hz (right_mem_Icc.mpr (by norm_num)) hx.2.le
    rw [z_two] at hl
    have hf : 0.6 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d6]
    rw [dz_formula hx]
    linarith only [mul_le_mul (ratio_bound hx.1 hx.2) (hf.trans hl)
      (by norm_num) (by linarith [ratio_bound hx.1 hx.2])]
  exact (closure_minimal ht hh (by rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 2)] :
    y ∈ closure (Ioo (0:ℝ) 2))).2

end Quantitative.Saddle
#print axioms Quantitative.Saddle.dz_bound
