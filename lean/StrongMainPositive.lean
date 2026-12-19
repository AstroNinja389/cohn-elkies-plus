import StrongMainPeak
import StrongMainRange

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem main_positive {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ d : ℕ in atTop, ∀ r : ℝ, shape d r ≤ threshold →
      coeff σ 2 ≤ 2*shape d r/π →
      0 < radial (family (mainP Kernel.U σ)) d 1 (r^2) := by
  obtain ⟨p,hp⟩ := main_peaks hσ
  filter_upwards [p.lower one_pos,eventually_gt_atTop 0] with d hh hd
  intro r hr hl
  obtain ⟨y,hy,he⟩ := coeff_hit hσ hr hl
  have ht : -y ∈ Icc (-2:ℝ) 0 :=
    ⟨neg_le_neg hy.2,neg_nonpos.mpr (depth_mem hy).1⟩
  have hf : phase (mainP Kernel.U σ) (shape d r) (-y) =
      horizontal (fullH+mainDual σ) (coeff σ y) y := by rw [he]; rfl
  rw [radial_eq (Kernel.background.potential hσ) hd r ht,hf]
  exact (exp_pos _).trans_le (hh _ _ (hp y hy))

def SmallModes (σ : ℝ) : Prop :=
  (∀ᶠ d : ℕ in atTop, ∀ r : ℝ, 0 < r → 2*shape d r/π < coeff σ 2 →
    0 ≤ radial (family (mainP Kernel.U σ)) d 1 (r^2)) ∧
  ∃ u v E : ℝ, 0 < u ∧ 0 < v ∧ 0 ≤ E ∧
    ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode (family (mainP Kernel.U σ)) d) u v E

theorem main_of_small (h : ∀ᶠ σ : ℝ in 𝓝[>] 0, SmallModes σ) : MainEstimates := by
  filter_upwards [self_mem_nhdsWithin,h] with σ hσ hh
  refine ⟨?_,hh.2⟩
  filter_upwards [main_positive hσ,hh.1] with d hu hl
  intro r hr ht
  rcases le_or_gt (coeff σ 2) (2*shape d r/π) with he | he
  · exact (hu r ht.le he).le
  exact hl r hr he

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_positive
#print axioms Quantitative.Saddle.main_of_small
