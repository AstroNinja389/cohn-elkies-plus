import StrongConformal

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

theorem cos_half : cos half ≤ 0.651 := by
  have hh : 0.418 ≤ sin (half/2) := by
    have hu := small_angles (x := half/2) (a := 0.43196) (b := 0.43198) (by norm_num)
      (by unfold half α; linarith [pi_gt_d6]) (by unfold half α; linarith [pi_lt_d6]) (by norm_num)
    linarith only [hu.2.2.1]
  have he := cos_two_mul (half/2)
  rw [show 2*(half/2) = half by ring] at he
  nlinarith only [he,sin_sq_add_cos_sq (half/2),hh]

theorem cos_phase {t : ℝ} (h : |t| ≤ π/2) : cos (t*α+α*π) ≤ 0.651 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine le_trans (cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_) cos_half
  · unfold half α; linarith [pi_pos]
  · unfold α; linarith [pi_pos]
  unfold half α
  linarith [pi_pos]

theorem W_disk {v : ℂ} (hv : ‖v‖ ≤ R) : (W v).re ≤ 0.651*‖W v‖ := by
  by_cases hn : ratio v = 0
  · have hh : W v = 0 := by
      rw [W,hn,Complex.zero_cpow (by exact_mod_cast α_pos.ne'),mul_zero]
    simp [hh]
  have hr : 0 ≤ (ratio v).re := by
    rw [ratio_re]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hv 2))
      (Complex.normSq_nonneg _)
  rw [W_exp hn,Complex.exp_re,Complex.norm_exp,mul_comm (0.651:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [Complex.add_im,Complex.im_mul_ofReal,Complex.log_im,Complex.mul_I_im,Complex.ofReal_re]
  exact cos_phase (Complex.abs_arg_le_pi_div_two_iff.mpr hr)

theorem fraction_norm {z : ℂ} (hz : z ≠ 1) (hr : z.re ≤ 0.651*‖z‖) :
    ‖↑(α*R)* (z+1)/(z-1)‖ ≤ 1.73 := by
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos α_pos R_pos),
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (1.73:ℝ),Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  simp only [map_one,mul_one,Complex.normSq_eq_norm_sq]
  unfold α R
  nlinarith only [hr,sq_nonneg (‖z‖-1),norm_nonneg z]

theorem zeta_disk {v : ℂ} (hv : ‖v‖ ≤ R) : ‖zeta v‖ ≤ 1.73 := by
  rw [zeta]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]; norm_num [α,R]
  exact fraction_norm (W_ne v) (W_disk hv)

def Hc (v : ℂ) := Φ v-cubic v

theorem Hc_size {u v : ℂ} (hu : ‖u‖ ≤ 1.73) (hv : ‖v‖ ≤ R) :
    ‖I*(↑(1-A)*u-u^3/3)-cubic v‖ ≤ 5.2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [cubic,norm_mul,norm_mul I,Complex.norm_I,one_mul,one_mul]
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  have ha : 0 ≤ 1-A := by norm_num [A,α,R]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
    norm_div,norm_div,norm_pow,norm_pow,show ‖(3:ℂ)‖ = 3 by norm_num]
  have hx := mul_le_mul_of_nonneg_left hu ha
  have hy := pow_le_pow_left₀ (norm_nonneg _) hv 3
  have hz := pow_le_pow_left₀ (norm_nonneg _) hu 3
  unfold A R α at hx ⊢
  unfold R at hv hy
  linarith only [hv,hx,hy,hz]

theorem Hc_disk {v : ℂ} (hv : ‖v‖ ≤ R) : ‖Hc v‖ ≤ 5.2 :=
  Hc_size (zeta_disk hv) hv

end Quantitative.Central
#print axioms Quantitative.Central.zeta_disk
#print axioms Quantitative.Central.Hc_disk
