import StrongZonalEntropy
import StrongRates

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

open Filter Topology Quantitative.Angle

theorem cutoff_identity {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    cutoffAt (0.5+t/(1-t)^2) = 2*slopeParam t := by
  have hh : 0 < 1-t := by linarith
  unfold cutoffAt slopeParam
  field_simp
  ring

theorem slope_increase {t s : ℝ} (ht : 0 < t) (hs : t < s) (hu : s < 1) :
    slopeParam t < slopeParam s := by
  unfold slopeParam
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have he : 0 < 1-t*s := by nlinarith
  linarith only [mul_pos (sub_pos.mpr hs) he]

theorem margin {t η : ℝ} (ht : 0 < t) (hu : t < 1) (hη : 0 < η) :
    ∃ s A : ℝ, 0 < s ∧ s < 1 ∧ 0 < A ∧ 2*slopeParam t < A ∧ A < 2*slopeParam s ∧
      KL (degreeParam s) < KL (degreeParam t)+η := by
  have hc : ContinuousAt degreeParam t := by
    unfold degreeParam
    fun_prop (disch := nlinarith)
  have he : ContinuousAt (fun x => KL (degreeParam x)) t := by
    have hh := degree_pos ht hu
    unfold KL
    exact ((continuousAt_const.add hc).mul ((continuousAt_const.add hc).log
      (show 1+degreeParam t ≠ 0 by positivity))).sub (hc.mul (hc.log hh.ne'))
  have hl : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hs',hh⟩ := (hl.and (((gt_mem_nhds hu).and (he.eventually (gt_mem_nhds
    (show KL (degreeParam t) < KL (degreeParam t)+η by linarith)))).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨A,hA,hA'⟩ := exists_between (mul_lt_mul_of_pos_left (slope_increase ht hs hs') two_pos)
  exact ⟨s,A,ht.trans hs,hs',(mul_pos two_pos (slope_pos ht)).trans hA,hA,hA',hh⟩

end Quantitative.Zonal
#print axioms Quantitative.Zonal.margin
