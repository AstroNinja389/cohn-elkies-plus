import StrongSlitAngles

/-! The coordinate t=R/v sends the exterior of the disk to the unit disk.
The function d is tanh(α atanh(t)). -/
noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central.Exterior

def p (t : ℂ) := (1+t)/(1-t)
def u (t : ℂ) := (p t) ^ (α:ℂ)
def d (t : ℂ) := if t = 1 then 1 else (u t-1)/(u t+1)

theorem p_re (t : ℂ) : (p t).re = (1-‖t‖^2)/Complex.normSq (1-t) := by
  simp only [p,Complex.div_re,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem p_im (t : ℂ) : (p t).im = 2*t.im/Complex.normSq (1-t) := by
  simp only [p,Complex.div_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem p_real {t : ℂ} (ht : ‖t‖ ≤ 1) : 0 ≤ (p t).re := by
  rw [p_re]
  exact div_nonneg (by nlinarith [norm_nonneg t]) (Complex.normSq_nonneg _)

theorem p_ne {t : ℂ} (h : t ≠ 1) (h' : t ≠ -1) : p t ≠ 0 :=
  div_ne_zero (by rwa [add_comm,Ne,add_eq_zero_iff_eq_neg]) (sub_ne_zero.mpr h.symm)

theorem p_slit {t : ℂ} (ht : ‖t‖ ≤ 1) (h : t ≠ 1) (h' : t ≠ -1) :
    p t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  rcases (p_real ht).eq_or_lt with he | he
  · exact .inr (fun hs => p_ne h h' (Complex.ext he.symm hs))
  exact .inl he

theorem u_exp {t : ℂ} (h : p t ≠ 0) : u t = Complex.exp (Complex.log (p t) * α) :=
  Complex.cpow_def_of_ne_zero h _

theorem u_real {t : ℂ} (ht : ‖t‖ ≤ 1) : 0 ≤ (u t).re := by
  by_cases hn : p t = 0
  · rw [u,hn,Complex.zero_cpow (by exact_mod_cast α_pos.ne'),Complex.zero_re]
  rw [u_exp hn,Complex.exp_re,Complex.im_mul_ofReal,Complex.log_im]
  apply mul_nonneg (exp_pos _).le
  apply cos_nonneg_of_mem_Icc
  obtain ⟨hl,hu⟩ := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (p_real ht))
  constructor <;> unfold α <;> linarith [pi_pos]

theorem u_den {t : ℂ} (ht : ‖t‖ ≤ 1) : u t+1 ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith [u_real ht]

theorem u_one {t : ℂ} (ht : ‖t‖ ≤ 1) (he : u t = 1) : t = 0 := by
  by_cases hn : p t = 0
  · rw [u,hn,Complex.zero_cpow (by exact_mod_cast α_pos.ne')] at he
    exact (zero_ne_one he).elim
  rw [u_exp hn,Complex.exp_eq_one_iff] at he
  obtain ⟨n,he⟩ := he
  have hi := congrArg Complex.im he
  rw [Complex.im_mul_ofReal,Complex.log_im] at hi
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  obtain ⟨hl,hu⟩ := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (p_real ht))
  unfold α at hi
  have hz : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [pi_pos]
    · exact h
    have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [pi_pos]
  rw [hz,Int.cast_zero,zero_mul] at he
  have hh := (mul_eq_zero.mp he).resolve_right (by exact_mod_cast α_pos.ne')
  have hp := Complex.exp_log hn
  rw [hh,Complex.exp_zero] at hp
  have h₁ : 1-t ≠ 0 := fun h => hn (by rw [p,h,div_zero])
  have ha := (div_eq_iff h₁).mp hp.symm
  linear_combination ha/2

theorem d_ne {t : ℂ} (ht : ‖t‖ ≤ 1) (hn : t ≠ 0) : d t ≠ 0 := by
  rw [d]
  split
  · exact one_ne_zero
  exact div_ne_zero (sub_ne_zero.mpr fun h => hn (u_one ht h)) (u_den ht)

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.d_ne
