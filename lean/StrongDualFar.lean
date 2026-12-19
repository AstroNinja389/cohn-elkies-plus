import StrongPoissonMass
import StrongPoissonShallow
import StrongUDual

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def depths := Icc (0.0006:ℝ) 2

theorem depth_mem {y : ℝ} (hy : y ∈ depths) : y ∈ Icc (0:ℝ) 2 :=
  ⟨le_trans (by norm_num) hy.1,hy.2⟩

open Quantitative.Central.Kernel in
theorem dual_values {y : ℝ} (hy : y ∈ depths) (s : ℝ) :
    0 ≤ (dualU (line y s)).re ∧ (dualU (line y s)).re ≤ 0.00967 ∧
      (y ≤ 1.55 → (dualU (line y s)).re ≤ 0.0004*y) := by
  let w := dual (line y s)
  let d := 2-y+τ
  have hw := regular_wall (dual_wall (line_wall (depth_mem hy) s))
  have hd : 0 < d := by unfold d; linarith [hy.2,τ_pos]
  have hu : d < 2 := by unfold d τ; linarith [hy.1]
  have he : w.im-τ = -d := by
    unfold w d
    rw [dual_im,line_eq,Complex.add_im,Complex.ofReal_im,axis_im]
    ring
  have ht (t : ℝ) : (Kernel.shift w t).im = -d := (shift_im _ _).trans he
  change 0 ≤ (U w).re ∧ (U w).re ≤ 0.00967 ∧ (y ≤ 1.55 → (U w).re ≤ 0.0004*y)
  refine ⟨?_,U_total hw hd hu he,?_⟩
  · have hh : mass*0 ≤ (U w).re := by
      apply U_ge hw
      intro t _
      rw [both,Complex.add_re]
      exact add_nonneg (k_nonneg hd hu (ht _)) (k_nonneg hd hu (ht _))
    simpa using hh
  intro hx
  have hl : 0.45 ≤ d := by unfold d; linarith [τ_pos]
  have hh : (U w).re ≤ mass*(2*(2-d)+2*(2-d)) := by
    apply U_le hw
    intro t _
    rw [both,Complex.add_re]
    exact add_le_add (k_shallow hl hu (ht _)) (k_shallow hl hu (ht _))
  unfold mass d at hh
  linarith only [hh,τ_pos,(depth_mem hy).1]

theorem dual_outer {y : ℝ} (hy : y ∈ depths) (s : ℝ) :
    (dualU (line y s)).re-(dualU (axis y)).re ≤ 0.0063*y ∧
    (y ≤ 1 → (dualU (line y s)).re-(dualU (axis y)).re ≤ 0.0004*y) := by
  have ht := (dual_values hy 0).1
  rw [line_zero] at ht
  have hh := dual_values hy s
  constructor
  · rcases le_total y 1.55 with h | h
    · linarith only [ht,hh.2.2 h,(depth_mem hy).1]
    linarith only [ht,hh.2.1,h]
  intro h
  linarith only [ht,hh.2.2 (by linarith)]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.dual_outer
