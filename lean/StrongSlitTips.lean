import StrongSlitRatio

/-! Continuity at the tips of the slits follows from the moduli of W
and 1/W. No choice of limiting argument at a tip is necessary. -/
noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central

theorem norm_W (v : ℂ) : ‖W v‖ = ‖ratio v‖^α := by
  rw [W,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_cpow_real]

theorem ratio_neg (v : ℂ) : ratio (-v) = (ratio v)⁻¹ := by
  simp [ratio,sub_eq_add_neg,inv_div]

theorem R_ne : (R:ℂ) ≠ 0 := by exact_mod_cast R_pos.ne'

theorem W_zero : ContinuousAt W (-(R:ℂ)) ∧ W (-(R:ℂ)) = 0 := by
  have hn : (R:ℂ)-(-R) ≠ 0 := by rw [sub_neg_eq_add,← two_mul]; exact mul_ne_zero two_ne_zero R_ne
  have hc : ContinuousAt ratio (-(R:ℂ)) := by
    unfold ratio
    apply ContinuousAt.div (f := fun z : ℂ => R+z) (g := fun z : ℂ => R-z)
    · fun_prop
    · fun_prop
    exact hn
  have he : ‖ratio (-(R:ℂ))‖^α = 0 := by simp [ratio,Real.zero_rpow α_pos.ne']
  have hz : W (-(R:ℂ)) = 0 := norm_eq_zero.mp ((norm_W _).trans he)
  refine ⟨?_,hz⟩
  rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_W]
  simpa only [he] using (hc.norm.rpow_const (p := α) (.inr α_pos.le)).tendsto

theorem W_inv_zero : ContinuousAt (fun v => (W v)⁻¹) (R:ℂ) ∧ (W R)⁻¹ = 0 := by
  have he (v : ℂ) : ‖(W v)⁻¹‖ = ‖W (-v)‖ := by
    rw [norm_inv,norm_W,norm_W,ratio_neg,norm_inv,Real.inv_rpow (norm_nonneg _)]
  have hz : (W R)⁻¹ = 0 := norm_eq_zero.mp ((he _).trans (by rw [W_zero.2,norm_zero]))
  refine ⟨?_,hz⟩
  rw [ContinuousAt,hz,tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [he]
  have hh : ContinuousAt (fun v => W (-v)) (R:ℂ) :=
    W_zero.1.comp (f := fun v : ℂ => -v) (by fun_prop)
  simpa only [W_zero.2,norm_zero] using hh.norm.tendsto

theorem right_tip {v : ℂ} (hv : v ≠ -(R:ℂ)) :
    zeta v = ↑(α*R)*(1+(W v)⁻¹)/(1-(W v)⁻¹) := by
  rw [zeta]
  split
  · subst v
    rw [W_inv_zero.2,add_zero,sub_zero,mul_one,div_one]
  next h =>
    have hn : ratio v ≠ 0 := div_ne_zero (by rwa [add_comm,Ne,add_eq_zero_iff_eq_neg])
      (sub_ne_zero.mpr (Ne.symm h))
    have hw : W v ≠ 0 := by rw [W_exp hn]; exact Complex.exp_ne_zero _
    have hd : W v-1 ≠ 0 := sub_ne_zero.mpr (W_ne _)
    rw [← div_div_div_cancel_right₀ hw (↑(α*R)*(W v+1)) (W v-1),
      mul_div_assoc,add_div,sub_div,div_self hw,one_div]

theorem zeta_tips : ContinuousAt zeta (-(R:ℂ)) ∧ ContinuousAt zeta (R:ℂ) := by
  have hn : (R:ℂ) ≠ -(R:ℂ) := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.neg_re,Complex.ofReal_re] at this
    linarith [R_pos]
  constructor
  · have hc : ContinuousAt (fun v => ↑(α*R)*(W v+1)/(W v-1)) (-(R:ℂ)) :=
      ((continuousAt_const (y := (↑(α*R):ℂ))).mul (W_zero.1.add (continuousAt_const (y := (1:ℂ))))).div
        (W_zero.1.sub (continuousAt_const (y := (1:ℂ)))) (sub_ne_zero.mpr (W_ne _))
    apply hc.congr
    filter_upwards [eventually_ne_nhds hn.symm] with v hv
    simp only [zeta,ite_eq_right hv]
  have hh := W_inv_zero.1
  have hc : ContinuousAt (fun v => ↑(α*R)*(1+(W v)⁻¹)/(1-(W v)⁻¹)) (R:ℂ) :=
    ((continuousAt_const (y := (↑(α*R):ℂ))).mul ((continuousAt_const (y := (1:ℂ))).add hh)).div
      ((continuousAt_const (y := (1:ℂ))).sub hh) (by change 1-(W R)⁻¹ ≠ 0; rw [W_inv_zero.2,sub_zero]; exact one_ne_zero)
  exact hc.congr ((eventually_ne_nhds hn).mono fun _ hv => (right_tip hv).symm)

end Quantitative.Central
#print axioms Quantitative.Central.zeta_tips
