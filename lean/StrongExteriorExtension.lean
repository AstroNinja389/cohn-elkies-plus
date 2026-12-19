import StrongExteriorCoeff
import StrongSlitModulus

/-! E is the analytic extension of v Hc(v) in the coordinate t=R/v.
Use its polynomial expression at zero and the quotient elsewhere. -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central.Exterior

def ζ (t : ℂ) : ℂ := ↑(α*R)/d t

def E (t : ℂ) : ℂ :=
  I*R^2*((1-A)*L t-R^2*(M t+L t^2+t^2*L t^3/3))

theorem ζ_eq {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ζ t = R/t*(1+t^2*L t) := by
  rw [ζ,← tb t,inverse ht,Complex.ofReal_mul]
  ring

theorem E_eq {t : ℂ} (ht : ‖t‖ ≤ 1) (hn : t ≠ 0) :
    E t = R/t*(I*(↑(1-A)*ζ t-ζ t^3/3)-cubic (R/t)) := by
  have he : (A:ℂ) = R^2*(t^2*M t-L t) := by
    rw [L_eq]
    linear_combination L_zero
  rw [E,ζ_eq ht,cubic,Complex.ofReal_sub,Complex.ofReal_one,he]
  field_simp
  ring

theorem E_diff {t : ℂ} (ht : ‖t‖ < 1) : DifferentiableAt ℂ E t := by
  have hl := (L_analytic ht).differentiableAt
  have hm : DifferentiableAt ℂ M t := (((L_analytic ht).dslope 0).dslope 0).differentiableAt
  unfold E
  fun_prop

theorem d_cont : ContinuousOn d {t | ‖t‖ ≤ 1} := by
  intro t ht
  by_cases h : t = 1
  · subst t; exact d_right
  by_cases h' : t = -1
  · subst t; exact d_left.continuousWithinAt
  exact (d_deriv ht h h').continuousAt.continuousWithinAt

theorem raw_cont {g : ℂ → ℂ} {t : ℂ} {S : Set ℂ} (hd : ContinuousWithinAt g S t)
    (hh : g t ≠ 0) (hn : t ≠ 0) :
    ContinuousWithinAt (fun z : ℂ => R/z*(I*(↑(1-A)*(↑(α*R)/g z)-(↑(α*R)/g z)^3/3)
      -cubic (R/z))) S t := by
  have hζ : ContinuousWithinAt (fun z => ↑(α*R)/g z) S t :=
    (continuousWithinAt_const (b := (↑(α*R):ℂ))).div hd hh
  have hv : ContinuousWithinAt (fun z : ℂ => R/z) S t :=
    (continuousWithinAt_const (b := (R:ℂ))).div continuousWithinAt_id hn
  have hp : Continuous (fun z : ℂ => I*(↑(1-A)*z-z^3/3)) := by fun_prop
  have hc : Continuous cubic := by unfold cubic; fun_prop
  exact hv.mul ((hp.continuousAt.comp_continuousWithinAt hζ).sub (hc.continuousAt.comp_continuousWithinAt hv))

theorem E_cont : ContinuousOn E {t | ‖t‖ ≤ 1} := by
  intro t ht
  by_cases hn : t = 0
  · subst t; exact (E_diff zero_small).continuousAt.continuousWithinAt
  let f (z : ℂ) := R/z*(I*(↑(1-A)*ζ z-ζ z^3/3)-cubic (R/z))
  have hd := d_cont t ht
  have hh := d_ne ht hn
  have hc : ContinuousWithinAt f {t | ‖t‖ ≤ 1} t := raw_cont hd hh hn
  apply hc.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,eventually_ne_nhdsWithin hn] with z hz hne
    exact E_eq hz hne
  exact E_eq ht hn

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.E_eq
#print axioms Quantitative.Central.Exterior.E_cont
