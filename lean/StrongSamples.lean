import StrongSigned
import StrongGramCover
import StrongLabels

noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Code

variable {ι : Type} {m : ℕ} {R δ : ℝ} {p : Parameters} {X : ι → Space m}

def sample (p : Parameters) (X : ι → Space m) (b : Pairs ι) : Sample :=
  (p,compress (entries X b))

theorem sample_bound (hr : 0 ≤ R) (h : ∀ i, ‖X i‖ ≤ R) (b : Pairs ι) :
    (sample p X b).2 ∈ Metric.closedBall (0 : Quad) R := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
  intro k
  change ‖compress (entries X b) k‖ ≤ R
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  rw [same_norm,entry_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

theorem length_bound (h : ∀ i, ‖X i‖ ≤ R) (a : Diff ι) :
    ‖difference X a‖^2 ∈ Set.Icc 0 ((2*R)^2) := by
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  unfold difference
  exact (norm_sub_le _ _).trans (by linarith [h (a 0).1,h (a 0).2])

theorem sample_close (hx : ∀ i, |‖X i‖^2 - p.1| ≤ δ/5) (b : Pairs ι)
    (hl : |‖difference X b.1‖^2-‖difference X b.2‖^2| ≤ δ/5) :
    mismatch (sample p X b) ≤ δ := by
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hx (siteIndex b k))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  push_cast at hn
  unfold mismatch sample
  simp only [same_norm,entry_norm,same_sum,(entry_sums X b).1,(entry_sums X b).2]
  linarith only [hn,hl]

theorem sample_target (p : Parameters) (X : ι → Space m) (b : Pairs ι) :
    let Z := (‖difference X b.1‖^2 + ‖difference X b.2‖^2)/8
    let H := ‖difference X b.1 - difference X b.2‖^2/4
    target (sample p X b) =
      model p.2.1 p.2.2.1 (p.1-Z) Z + p.2.2.2 * H +
        4.4*exp (-8*Angle.reference p.2.2.1 p.2.1) := by
  simp only [target,sample,Zmean,Hsq,same_sum,same_error,(entry_sums X b).1,(entry_sums X b).2]

theorem sample_count [Fintype ι] {U : Set Sample} {η : ℝ}
    (hu : ClassEstimate m η δ U)
    (hs : ∀ i j, i ≠ j → 1 ≤ ‖X i-X j‖^2) (s : Finset (Pairs ι))
    (ha : ∀ b ∈ s, sample p X b ∈ U) (hc : ∀ b ∈ s, mismatch (sample p X b) ≤ δ)
    {b : Pairs ι} (hb : b ∈ s) :
    (s.card : ℝ) ≤ Fintype.card ι * exp (dim m * (target (sample p X b) + η)) := by
  obtain ⟨k,hk⟩ := hu (fun c : s => entries X c.val) (fun c => sample p X c.val)
    (entries_legal hs s) (fun c => (compressed _).symm)
    (fun c => ha _ c.property) (fun c => hc _ c.property) ⟨b,hb⟩
  rw [Fintype.card_coe] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (entries_card X s k)) (exp_pos _).le)

end Quantitative.Code
#print axioms Quantitative.Code.sample_close
#print axioms Quantitative.Code.sample_target
#print axioms Quantitative.Code.sample_count
