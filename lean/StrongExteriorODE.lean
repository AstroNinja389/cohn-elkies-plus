import StrongExteriorRatio

noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central.Exterior

theorem u_deriv {t : ℂ} (ht : ‖t‖ ≤ 1) (h : t ≠ 1) (h' : t ≠ -1) :
    HasDerivAt u (2*α*u t/(1-t^2)) t := by
  have hn : 1-t ≠ 0 := sub_ne_zero.mpr h.symm
  have hp : 1+t ≠ 0 := by rwa [add_comm,Ne,add_eq_zero_iff_eq_neg]
  have hf : HasDerivAt p (2/(1-t)^2) t := by
    have hh := ((hasDerivAt_id' t).const_add 1).fun_div ((hasDerivAt_id' t).const_sub 1) hn
    simp only [one_mul,mul_neg,mul_one,sub_neg_eq_add] at hh
    convert hh using 1 <;> try rfl
    ring
  have hh := hf.cpow_const (c := (α:ℂ)) (p_slit ht h h')
  rw [Complex.cpow_sub _ _ (p_ne h h'),Complex.cpow_one] at hh
  convert hh using 1 <;> try rfl
  rw [show 1-t^2 = (1-t)*(1+t) by ring,u]
  generalize p t ^ (α:ℂ) = y
  rw [p]
  field_simp

theorem d_deriv {t : ℂ} (ht : ‖t‖ ≤ 1) (h : t ≠ 1) (h' : t ≠ -1) :
    HasDerivAt d (α*(1-d t^2)/(1-t^2)) t := by
  have hu := u_deriv ht h h'
  have hn := u_den ht
  have hh := (hu.sub_const 1).fun_div (hu.add_const 1) hn
  have he : 1-t^2 ≠ 0 := by
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h.symm) (by rwa [add_comm,Ne,add_eq_zero_iff_eq_neg])
  have hg : d =ᶠ[𝓝 t] (fun x => (u x-1)/(u x+1)) := by
    filter_upwards [eventually_ne_nhds h] with z hz
    simp only [d,ite_eq_right hz]
  convert hh.congr_of_eventuallyEq hg using 1
  rw [hg.eq_of_nhds]
  field_simp
  ring

theorem endpoints {t : ℂ} (ht : ‖t‖ < 1) : t ≠ 1 ∧ t ≠ -1 := by
  constructor <;> rintro rfl <;> simp at ht

theorem ode {t : ℂ} (ht : ‖t‖ < 1) :
    HasDerivAt d (α*(1-d t^2)/(1-t^2)) t :=
  d_deriv ht.le (endpoints ht).1 (endpoints ht).2

theorem d_analytic {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ d t := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ht)] with z hz
  exact (ode hz).differentiableAt

@[simp] theorem d_zero : d 0 = 0 := by simp [d,u,p]

@[simp] theorem deriv_zero : deriv d 0 = α := by
  simpa using (ode (t := 0) (by norm_num)).deriv

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.ode
#print axioms Quantitative.Central.Exterior.d_analytic
