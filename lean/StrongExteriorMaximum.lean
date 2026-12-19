import StrongExteriorExtension

noncomputable section
open Real Set Filter Topology Metric
open Complex (I)
namespace Quantitative.Central.Exterior

theorem u_circle {t : ℂ} (ht : ‖t‖ = 1) : (u t).re ≤ 0.651*‖u t‖ := by
  by_cases hn : p t = 0
  · rw [u,hn,Complex.zero_cpow (by exact_mod_cast α_pos.ne')]
    simp
  have hh : (p t).re = 0 := by simp [p_re,ht]
  have ha : |(p t).arg| = π/2 := by
    refine le_antisymm (Complex.abs_arg_le_pi_div_two_iff.mpr hh.ge) (not_lt.mp ?_)
    rw [Complex.abs_arg_lt_pi_div_two_iff]
    simp [hh,hn]
  rw [u_exp hn,Complex.norm_exp,Complex.exp_re,Complex.im_mul_ofReal,Complex.log_im,
    ← cos_abs,abs_mul,ha,abs_of_pos α_pos,show π/2*α = half by unfold half; ring,mul_comm]
  exact mul_le_mul_of_nonneg_right cos_half (exp_pos _).le

theorem ζ_circle {t : ℂ} (ht : ‖t‖ = 1) : ‖ζ t‖ ≤ 1.73 := by
  by_cases h : t = 1
  · subst t
    rw [ζ,d_one,div_one,Complex.norm_real,Real.norm_eq_abs]
    norm_num [α,R]
  have hn : t ≠ 0 := by intro he; simp [he] at ht
  rw [ζ,d,ite_eq_right h,div_div_eq_mul_div]
  exact fraction_norm (fun he => hn (u_one ht.le he)) (u_circle ht)

theorem E_circle {t : ℂ} (ht : ‖t‖ = 1) : ‖E t‖ ≤ 7.5 := by
  have hn : t ≠ 0 := by intro he; simp [he] at ht
  have hr : ‖(R:ℂ)/t‖ = R := by
    rw [norm_div,ht,div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R_pos]
  rw [E_eq ht.le hn,norm_mul,hr]
  refine (mul_le_mul_of_nonneg_left (Hc_size (ζ_circle ht) hr.le) R_pos.le).trans ?_
  norm_num [R]

theorem E_bound {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖E t‖ ≤ 7.5 := by
  have hc : DiffContOnCl ℂ E (ball (0:ℂ) 1) := by
    constructor
    · intro z hz
      exact (E_diff (by simpa using hz)).differentiableWithinAt
    rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    exact E_cont.mono (by intro z hz; simpa using hz)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ))) hc
  · rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    intro z hz
    exact E_circle (by simpa using hz)
  rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
  simpa using ht

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.E_bound
