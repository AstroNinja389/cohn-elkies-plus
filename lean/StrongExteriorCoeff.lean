import StrongExteriorSlope

/-! The ODE fixes the coefficient at t³ and therefore the cancellation at infinity. -/
noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central.Exterior

theorem d_expansion {t : ℂ} (ht : ‖t‖ < 1) :
    deriv d t = α+3*t^2*e t+t^3*deriv e t := by
  have he := (e_analytic ht).differentiableAt.hasDerivAt
  have hd := ((hasDerivAt_id' t).const_mul (α:ℂ)).add (((hasDerivAt_id' t).pow 3).mul he)
  have heq : d =ᶠ[𝓝 t] (fun x => α*x+x^3*e x) := Eventually.of_forall d_eq
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  norm_num
  ring

theorem e_ode {t : ℂ} (ht : ‖t‖ < 1) (hn : t ≠ 0) :
    (3*e t+t*deriv e t)*(1-t^2) = α*(1-b t^2) := by
  obtain ⟨hl,hu⟩ := endpoints ht
  have hh : 1-t^2 ≠ 0 := by
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hl.symm) (by rwa [add_comm,Ne,add_eq_zero_iff_eq_neg])
  have he := (eq_div_iff hh).mp (ode ht).deriv
  rw [d_expansion ht,← tb t] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination he

theorem e_zero : 3*e 0 = α*(1-(α:ℂ)^2) := by
  have hc := (e_analytic zero_small).continuousAt
  have hd := (e_analytic zero_small).deriv.continuousAt
  have hb := (b_analytic zero_small).continuousAt
  let f (z : ℂ) := (3*e z+z*deriv e z)*(1-z^2)
  let g (z : ℂ) := α*(1-b z^2)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have he : f =ᶠ[𝓝[≠] 0] g := by
    have hu : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds zero_small)
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with z hn hz
    exact e_ode hz hn
  have hh := tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) he
  simpa [f,g,b_zero] using hh

def L (t : ℂ) := -e t/b t
def M := second L

theorem L_zero : (R:ℂ)^2 * L 0 = -A := by
  have ha : (α:ℂ) ≠ 0 := by exact_mod_cast α_pos.ne'
  rw [L,b_zero,A]
  push_cast
  field_simp
  linear_combination -(R:ℂ)^2*e_zero

theorem L_analytic {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ L t :=
  (e_analytic ht).neg.fun_div (b_analytic ht) (b_ne ht.le)

theorem L_even : evenDisk L := by
  intro t ht
  rw [L,L,b_even t ht,e_even t ht]

theorem L_eq (t : ℂ) : t^2*M t = L t-L 0 :=
  second_eq (L_analytic zero_small) L_even t

theorem inverse {t : ℂ} (ht : ‖t‖ ≤ 1) : 1+t^2*L t = (α:ℂ)/b t := by
  have hb := b_ne ht
  rw [L]
  field_simp
  linear_combination b_eq t

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.L_zero
#print axioms Quantitative.Central.Exterior.inverse
