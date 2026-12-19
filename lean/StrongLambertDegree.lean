import StrongLambertNodes
import StrongKLLine

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

open Quantitative.Angle

def degree (s : ℝ) := exp (-(2*s))/(1-exp (-(2*s)))

theorem degree_pos {s : ℝ} (hs : 0 < s) : 0 < degree s :=
  div_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

theorem degree_anti {s t : ℝ} (hs : 0 < s) (h : s < t) : degree t < degree s := by
  have ha : exp (-(2*s)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he : exp (-(2*t)) < exp (-(2*s)) := exp_lt_exp.mpr (by linarith)
  unfold degree
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem node_degree {s : ℝ} (hs : 0 < s) : degree s*(1+degree s) = node s := by
  have ha : exp (-(2*s)) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [← w_double]
  unfold w degree
  field_simp [show 0 < 1-exp (-(2*s)) by linarith]
  ring

theorem entropy_degree {s : ℝ} (hs : 0 < s) : KL (degree s) = entropy s := by
  have ha : 0 < 1-exp (-(2*s)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : 1+degree s = 1/(1-exp (-(2*s))) := by
    unfold degree
    field_simp
    ring
  rw [KL,he,log_div one_ne_zero ha.ne',log_one,degree,
    log_div (exp_pos _).ne' ha.ne',log_exp,entropy]
  field_simp
  ring

theorem KL_increasing : StrictMonoOn KL (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt KL (log (1+x)-log x) x := by
    have hu := (hasDerivAt_id' x).const_add (1:ℝ)
    have hv := hasDerivAt_id' x
    convert (hu.mul (hu.log (by positivity))).sub (hv.mul (hv.log hx.ne')) using 1
    · rfl
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd x hp).deriv]
  exact sub_pos.mpr (log_lt_log hp (by linarith))

end Quantitative.Lambert
#print axioms Quantitative.Lambert.entropy_degree
#print axioms Quantitative.Lambert.KL_increasing
