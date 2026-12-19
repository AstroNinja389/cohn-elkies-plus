import StrongCompression

noncomputable section
open Real Filter Topology Quantitative.Angle Quantitative.FourPoint
namespace Quantitative.Code

/-- Target squared radius, width, ratio and penalty. -/
abbrev Parameters := ℝ × ℝ × ℝ × ℝ
abbrev Sample := Parameters × Quad

def admissible (p : Parameters) : Prop :=
  0 < p.1 ∧ 0.75 ≤ p.2.1 ∧ 0.92 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 ∧ 2 ≤ p.2.2.2

def Zmean (u : Quad) := (‖u 0+u 1‖^2 + ‖u 2+u 3‖^2)/8
def Hsq (u : Quad) := ‖u 0+u 1-(u 2+u 3)‖^2/4

def target (q : Sample) : ℝ :=
  model q.1.2.1 q.1.2.2.1 (q.1.1-Zmean q.2) (Zmean q.2) +
  q.1.2.2.2 * Hsq q.2 + 4.4*exp (-8*reference q.1.2.2.1 q.1.2.1)

def mismatch (q : Sample) : ℝ :=
  (∑ i, |‖q.2 i‖^2-q.1.1|) + |‖q.2 0+q.2 1‖^2-‖q.2 2+q.2 3‖^2|

theorem mismatch_cont : Continuous mismatch := by
  unfold mismatch
  fun_prop

theorem gram_cont : Continuous (fun q : Sample => matrix q.2) := by
  unfold matrix
  exact continuous_pi fun i => continuous_pi fun j => by fun_prop

theorem target_cont {q : Sample} (h : admissible q.1) : ContinuousAt target q := by
  have hx := h.1
  have hw : 0 < q.1.2.1 := by linarith [h.2.1]
  have hr : 0 < q.1.2.2.1 := by linarith [h.2.2.1]
  unfold target model omegaAt reference Zmean Hsq
  simp only [sub_add_cancel]
  fun_prop (disch := positivity)

theorem exact_sample {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {q : Sample} (h : admissible q.1) (he : mismatch q ≤ 0) {η : ℝ} (hη : 0 < η) :
    Counts (matrix q.2) (target q + η) := by
  unfold mismatch at he
  have ht : 0 ≤ ∑ i, |‖q.2 i‖^2-q.1.1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn (i : Fin 4) : ‖q.2 i‖^2 = q.1.1 := by
    have hh := Finset.single_le_sum (f := fun j => |‖q.2 j‖^2-q.1.1|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (hh.trans (by linarith [abs_nonneg (‖q.2 0+q.2 1‖^2-‖q.2 2+q.2 3‖^2)])))
  have ha : ‖q.2 0+q.2 1‖^2 = ‖q.2 2+q.2 3‖^2 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  exact proposition_one hk hg hs h.2.2.1 h.2.2.2.1 h.2.1 h.2.2.2.2 q.2 h.1 hn
    (Z := Zmean q.2) (H := Hsq q.2) (by unfold Zmean; linarith)
    (by unfold Zmean; linarith) (by unfold Hsq; ring) hη

end Quantitative.Code
#print axioms Quantitative.Code.target_cont
#print axioms Quantitative.Code.exact_sample
