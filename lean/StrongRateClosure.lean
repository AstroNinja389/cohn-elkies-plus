import StrongRates

noncomputable section
open Real Filter Topology Quantitative.Angle
namespace Quantitative.Code

theorem KernelRate.close {a F : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ A B : ℝ, a ≤ A ∧ B ≤ F+ε ∧ KernelRate A B) :
    KernelRate a F := by
  intro η hη
  obtain ⟨A,B,hA,hB,hr⟩ := h (η/2) (by positivity)
  obtain ⟨C,γ,hC,hg,hh⟩ := hr (η/2) (by positivity)
  refine ⟨C,γ,hA.trans_lt hC,hg,?_⟩
  filter_upwards [hh] with m he
  obtain ⟨f,hf⟩ := he
  refine ⟨f,{hf with bound := {hf.bound with diag := ?_}}⟩
  intro x
  exact (hf.bound.diag x).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) (dim_pos m).le))

theorem cutoff_increasing {x y : ℝ} (hx : 0 < x) (h : x < y) : cutoffAt x < cutoffAt y := by
  unfold cutoffAt
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem cutoff_positive {x : ℝ} (hx : 1/2 < x) : 0 < cutoffAt x := by
  unfold cutoffAt
  rw [sub_pos,div_lt_one (by linarith)]
  linarith

end Quantitative.Code
#print axioms Quantitative.Code.KernelRate.close
