import StrongExteriorRatio

noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central.Exterior

theorem u_neg_one : u (-1) = 0 := by
  rw [u,show p (-1) = 0 by simp [p],Complex.zero_cpow (by exact_mod_cast α_pos.ne')]

@[simp] theorem d_one : d 1 = 1 := by simp [d]

@[simp] theorem d_neg_one : d (-1) = -1 := by
  rw [d,ite_eq_right (by norm_num : (-1:ℂ) ≠ 1),u_neg_one]
  norm_num

theorem u_neg {t : ℂ} (ht : ‖t‖ ≤ 1) : u (-t) = (u t)⁻¹ := by
  have ha := Complex.arg_lt_pi_iff.mpr (Or.inl (p_real ht))
  have he : p (-t) = (p t)⁻¹ := by simp [p,sub_eq_add_neg,inv_div]
  rw [u,u,he,Complex.inv_cpow _ _ ha.ne]

theorem d_odd {t : ℂ} (ht : ‖t‖ ≤ 1) : d (-t) = -d t := by
  by_cases h : t = 1
  · subst t; simp
  by_cases h' : t = -1
  · subst t; simp
  have hu : u t ≠ 0 := by rw [u,Ne,Complex.cpow_eq_zero_iff]; simp [p_ne h h']
  have hn := u_den ht
  have he : -t ≠ 1 := fun e => h' (neg_eq_iff_eq_neg.mp e)
  rw [d,d,ite_eq_right he,ite_eq_right h,u_neg ht,← neg_div]
  rw [div_eq_div_iff (by rw [← u_neg ht]; exact u_den (by simpa using ht)) hn]
  field_simp
  ring

theorem d_left : ContinuousAt d (-1) := by
  have hp : ContinuousAt p (-1) := by
    unfold p
    fun_prop (disch := norm_num)
  have hc : ContinuousAt u (-1) := by
    rw [ContinuousAt,u_neg_one,tendsto_zero_iff_norm_tendsto_zero]
    simp only [u,Complex.norm_cpow_real]
    have he : ‖p (-1)‖^α = 0 := by simp [p,Real.zero_rpow α_pos.ne']
    simpa only [he] using (hp.norm.rpow_const (p := α) (.inr α_pos.le)).tendsto
  have hh : ContinuousAt (fun z => (u z-1)/(u z+1)) (-1) :=
    (hc.sub (continuousAt_const (y := (1:ℂ)))).div (hc.add (continuousAt_const (y := (1:ℂ))))
      (u_den (by simp))
  apply hh.congr
  filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 1)] with z hz
  simp only [d,ite_eq_right hz]

theorem d_right : ContinuousWithinAt d {t | ‖t‖ ≤ 1} 1 := by
  have hc : ContinuousAt (fun t => -d (-t)) (1:ℂ) :=
    (d_left.comp (f := fun z : ℂ => -z) (by fun_prop)).neg
  apply hc.continuousWithinAt.congr
  · intro z hz
    rw [d_odd hz,neg_neg]
  simp

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.d_odd
#print axioms Quantitative.Central.Exterior.d_right
