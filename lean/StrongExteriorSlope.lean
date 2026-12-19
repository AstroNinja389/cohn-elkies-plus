import StrongExteriorODE
import StrongExteriorParity

/-! Division by t² for an even analytic function after subtracting its value at zero. -/
noncomputable section
open Real Set Filter Topology
namespace Quantitative.Central.Exterior

def second (f : ℂ → ℂ) := dslope (dslope f 0) 0

def evenDisk (f : ℂ → ℂ) := ∀ t : ℂ, ‖t‖ < 1 → f (-t) = f t

theorem zero_small : ‖(0:ℂ)‖ < 1 := by norm_num

theorem divide (f : ℂ → ℂ) (z : ℂ) : z*dslope f 0 z = f z-f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

theorem even_deriv {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (he : evenDisk f) :
    deriv f 0 = 0 := by
  have hd := ha.differentiableAt.hasDerivAt
  have hh := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℂ)).neg (by simp)
  have heq : f =ᶠ[𝓝 0] f ∘ (fun z => -z) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds zero_small)]
      with z hz using (he z hz).symm
  have he' := (hh.congr_of_eventuallyEq heq).deriv
  linear_combination he'/2

theorem second_eq {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (he : evenDisk f) (z : ℂ) :
    z^2*second f z = f z-f 0 := by
  rw [second,pow_two,mul_assoc,divide,dslope_same,even_deriv ha he,sub_zero,divide]

theorem even_second {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (he : evenDisk f) :
    evenDisk (second f) := by
  intro t ht
  by_cases hn : t = 0
  · simp [hn]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  conv_lhs => lhs; rw [← neg_sq t]
  rw [second_eq ha he,second_eq ha he,he t ht]

def b := dslope d 0
def e := second b

theorem b_zero : b 0 = α := by rw [b,dslope_same,deriv_zero]

theorem b_analytic {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ b t := (d_analytic ht).dslope 0

theorem tb (t : ℂ) : t*b t = d t := by rw [b,divide,d_zero,sub_zero]

theorem b_ne {t : ℂ} (ht : ‖t‖ ≤ 1) : b t ≠ 0 := by
  by_cases hn : t = 0
  · rw [hn,b_zero]; exact_mod_cast α_pos.ne'
  exact fun h => d_ne ht hn (by rw [← tb t,h,mul_zero])

theorem b_even : evenDisk b := by
  intro t ht
  by_cases hn : t = 0
  · simp [hn]
  apply mul_left_cancel₀ hn
  have hh := tb (-t)
  rw [neg_mul,d_odd ht.le] at hh
  exact (neg_inj.mp hh).trans (tb t).symm

theorem e_analytic {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ e t :=
  ((b_analytic ht).dslope 0).dslope 0

theorem e_even : evenDisk e := even_second (b_analytic zero_small) b_even

theorem b_eq (t : ℂ) : b t = α+t^2*e t := by
  rw [e,second_eq (b_analytic zero_small) b_even,b_zero,add_sub_cancel]

theorem d_eq (t : ℂ) : d t = α*t+t^3*e t := by
  rw [← tb,b_eq]
  ring

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.d_eq
#print axioms Quantitative.Central.Exterior.e_even
