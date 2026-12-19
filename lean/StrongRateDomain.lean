import StrongThetaOnLine
import StrongThetaEdges

noncomputable section
open Real Set Filter Topology Quantitative.FourPoint
namespace Quantitative.Central

theorem excess_eq (u : ℝ) : excess u = rate (min u 1) := by
  unfold excess
  split
  · rw [min_eq_left (by linarith)]
  rw [min_eq_right (by linarith)]
  simp [rate]

theorem rate_cont {α : Type*} [TopologicalSpace α] {z : α → ℂ} {a : α → ℝ} {w : α}
    (hz : ContinuousAt z w) (ha : ContinuousAt a w) (hp : 0 < (z w).re) :
    ContinuousAt (fun x => arcRate (z x) (a x)) w := by
  have hc : ContinuousAt (fun x => 2*(z x).re/π) w :=
    (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hz)).div_const _
  have hm := hc.min (continuousAt_const (y := (1:ℝ)))
  have hh : 0 < min (2*(z w).re/π) 1 := by positivity
  simp only [arcRate,excess_eq,rate]
  exact ((((ha.sub continuousAt_const).add continuousAt_const).sub hc).add
    ((hm.sub continuousAt_const).sub (hm.log hh.ne')))

def contourRate (P : ℂ → ℂ) (z : ℂ) := arcRate (Z z) (H z + P z).re

structure Chart (P : ℂ → ℂ) (D : Set ℂ) : Prop where
  domain : Path.Domain D
  inside : D ⊆ strip
  analytic : ∀ z ∈ D, DifferentiableAt ℂ P z

variable {P : ℂ → ℂ} {D : Set ℂ}

theorem Chart.open_rate (h : Chart P D) (A : ℝ) :
    IsOpen {z ∈ D | contourRate P z < A} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz,ht⟩
  have hc : ContinuousAt (contourRate P) z :=
    rate_cont (Z_diff (h.inside hz)).continuousAt
      (Complex.continuous_re.continuousAt.comp
        ((H_deriv (h.inside hz)).continuousAt.add (h.analytic z hz).continuousAt))
      (Z_pos (h.inside hz))
  exact inter_mem (h.domain.isOpen.mem_nhds hz) (hc.eventually (gt_mem_nhds ht))

theorem Chart.wave_diff (h : Chart P D) (p : Cell) :
    DifferentiableOn ℂ (Rectangle.wave p (H+P) Z) D := by
  intro z hz
  have he := h.inside hz
  have hh := (H_deriv he).differentiableAt.add (h.analytic z hz)
  have hc := (p.gaussian_diff (Z_pos he)).comp z (Z_diff he)
  exact ((hh.const_mul _).cexp.mul (hc.sub_const 1)).differentiableWithinAt

theorem real_wave (p : Cell) (P : ℂ → ℂ) (s : ℝ) :
    Rectangle.wave p (H+P) Z s = offLine P p s := by
  rw [Rectangle.wave,Pi.add_apply,offLine,family,Z_line]

end Quantitative.Central
#print axioms Quantitative.Central.Chart.open_rate
#print axioms Quantitative.Central.Chart.wave_diff
