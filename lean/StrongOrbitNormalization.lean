import StrongOrbitTrace

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Quantitative.Orbit

variable {X G : Type} [TopologicalSpace X] {ρ : G → X → X}

theorem normalize [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {c : X → ℝ} (hc : Regular ρ c)
    (hn : ∀ x, 0 ≤ c x) (hp : ∀ᵐ x ∂μ, c x ≠ 0) :
    ∃ r : X → ℝ, Regular ρ r ∧ (∀ x, 0 ≤ r x) ∧ (∀ x, r x*c x ≤ 1) ∧
      0.8 ≤ ∫ x, r x*c x ∂μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.cont.continuousOn
  obtain ⟨y,hy⟩ := hp.exists
  have hb (x : X) : c x ≤ C := hC (mem_image_of_mem c (mem_univ x))
  have hCpos : 0 < C := (lt_of_le_of_ne (hn y) (Ne.symm hy)).trans_le (hb y)
  let u := fun x => 1 - C⁻¹*c x
  have hu : Regular ρ u := (Regular.const 1).sub ((Regular.const _).mul hc)
  have hlo (x : X) : 0 ≤ u x :=
    sub_nonneg.mpr (by rw [inv_mul_le_iff₀ hCpos,mul_one]; exact hb x)
  have hhi (x : X) : u x ≤ 1 :=
    sub_le_self _ (mul_nonneg (inv_nonneg.mpr hCpos.le) (hn x))
  have ht : Tendsto (fun n : ℕ => ∫ x, u x ^ n ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hu.cont.pow n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hlo x) _)]
      exact pow_le_one₀ (hlo x) (hhi x)
    · filter_upwards [hp] with x hx
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (hlo x)
        (sub_lt_self _ (mul_pos (inv_pos.mpr hCpos) (lt_of_le_of_ne (hn x) (Ne.symm hx))))
  obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 0.2 by norm_num))).exists
  let r := fun x => (∑ i ∈ Finset.range n, u x ^ i) * C⁻¹
  have he (x : X) : r x*c x = 1-u x^n := by
    have hg := geom_sum_mul (u x) n
    rw [show u x-1 = -(C⁻¹*c x) by unfold u; ring,mul_neg] at hg
    unfold r
    rw [mul_assoc]
    linarith
  refine ⟨r,(Regular.sum _ (fun i x => u x ^ i) fun i _ => hu.pow i).mul (Regular.const _),
    fun x => mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (hlo x) _) (by positivity),
    fun x => by rw [he]; exact sub_le_self _ (pow_nonneg (hlo x) _),?_⟩
  simp_rw [he]
  have hi : Integrable (fun x => u x ^ n) μ := (hu.cont.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const (1:ℝ)) hi,integral_const,probReal_univ,one_smul]
  change (∫ x, u x ^ n ∂μ) < 0.2 at hn'
  linarith

end Quantitative.Orbit
#print axioms Quantitative.Orbit.normalize
