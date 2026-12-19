import StrongPacking

/-! Upper density is the limsup of the fraction of a growing cube covered by
open balls. The supremum is over all separated sets of centers. -/
noncomputable section
open Real MeasureTheory Metric Filter
open scoped Topology
namespace Quantitative
variable {d : ℕ}

theorem cube_volume {L : ℝ} (hL : 0 < L) : volume.real (cube d L) = (2 * L) ^ d := by
  let a : Fin d → ℝ := fun _ => -L
  let b : Fin d → ℝ := fun _ => L
  have he : cube d L = WithLp.ofLp ⁻¹' Set.Icc a b := by
    ext x
    change (∀ i, |x i| ≤ L) ↔ (∀ i, -L ≤ x i) ∧ (∀ i, x i ≤ L)
    simp only [abs_le, forall_and]
  have hab : a ≤ b := fun _ => neg_le_self hL.le
  unfold Measure.real
  rw [he, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal hab]
  simp [a, b, two_mul]

def Packing.fraction (p : Packing d) (L : ℝ) : ℝ :=
  volume.real (cube d L ∩ ⋃ x ∈ p.centers, ball x (radius d)) / (2 * L) ^ d

def Packing.density (p : Packing d) : ℝ := limsup p.fraction atTop
def optimum (d : ℕ) : ℝ := ⨆ p : Packing d, p.density

theorem Packing.density_bounds (p : Packing d) : 0 ≤ p.density ∧ p.density ≤ 1 := by
  have hl : ∀ᶠ L in atTop, 0 ≤ p.fraction L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact div_nonneg measureReal_nonneg (by positivity)
  have hu : ∀ᶠ L in atTop, p.fraction L ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    unfold fraction
    rw [div_le_one (by positivity)]
    exact (measureReal_mono Set.inter_subset_left
      (cube_bounded d L).measure_lt_top.ne).trans_eq (cube_volume hL)
  refine ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le hu) ?_,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hl) hu⟩
  intro b hb
  obtain ⟨L, h, h'⟩ := (hl.and hb).exists
  exact h.trans h'

theorem optimum_nonneg (d : ℕ) : 0 ≤ optimum d :=
  Real.iSup_nonneg fun p => p.density_bounds.1

theorem Packing.density_le_optimum (p : Packing d) : p.density ≤ optimum d :=
  le_ciSup (show BddAbove (Set.range (@Packing.density d)) from
    ⟨1, by rintro _ ⟨q, rfl⟩; exact q.density_bounds.2⟩) p

private theorem translated_ball (x : Space d) :
    volume.real (ball x (radius d)) = ballVolume d := by
  have he : ball x (radius d) = (fun y => y + -x) ⁻¹' ball 0 (radius d) := by
    ext y
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  unfold ballVolume Measure.real
  rw [he, measure_preimage_add_right]

/-- Every ball meeting the test cube has its center in the cube enlarged
by one radius on each side. Repeating this enlarged cube costs one more
radius on each side. -/
theorem Packing.covered_le (p : Packing d) (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    p.fraction L ≤ ballVolume d *
      (p.repeatCube hd (L + radius d) (add_pos hL (radius_pos hd))).intensity *
      (1 + 2 * radius d / L) ^ d := by
  let s := (p.finite_in_cube hd (L + radius d)).toFinset
  let b := fun x : Space d => ball x (radius d)
  have sub : cube d L ∩ (⋃ x ∈ p.centers, b x) ⊆ ⋃ x ∈ s, b x := by
    rintro y ⟨hy, h⟩
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp h
    refine Set.mem_iUnion₂.mpr ⟨x, ?_, hyx⟩
    apply (p.finite_in_cube hd (L + radius d)).mem_toFinset.mpr
    refine ⟨fun i => ?_, hx⟩
    have hh := (PiLp.dist_apply_le y x i).trans_lt (mem_ball.mp hyx)
    rw [Real.dist_eq] at hh
    exact abs_le.mpr (by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hy i)
      obtain ⟨h₃, h₄⟩ := abs_lt.mp hh
      constructor <;> linarith)
  have finite : volume (⋃ x ∈ s, b x) ≠ ⊤ :=
    measure_biUnion_ne_top s.finite_toSet (fun _ _ => measure_ball_lt_top.ne)
  have cover := (measureReal_mono sub finite).trans (measureReal_biUnion_finset_le s b)
  have hs : (∑ x ∈ s, volume.real (b x)) = s.card * ballVolume d := by
    simp [b, translated_ball]
  rw [hs] at cover
  refine (div_le_div_of_nonneg_right cover (by positivity : 0 ≤ (2 * L) ^ d)).trans_eq ?_
  change (s.card : ℝ) * ballVolume d / (2 * L) ^ d =
    ballVolume d * ((s.card : ℝ) / (2 * (L + radius d + radius d)) ^ d) *
      (1 + 2 * radius d / L) ^ d
  have hr := radius_pos hd
  rw [show 1 + 2 * radius d / L = 2 * (L + radius d + radius d) / (2 * L) by
    field_simp; ring, div_pow]
  field_simp

/-- Taking the size of the test cube to infinity removes both margins.
In particular arbitrary packings can be bounded using only cubic periods. -/
theorem periodize (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : c < optimum d) :
    ∃ p : Cell, p.dim = d ∧ c < ballVolume d * p.intensity := by
  by_contra! h
  have : Nonempty (Packing d) := ⟨⟨∅, by simp⟩⟩
  apply hc.not_ge
  apply ciSup_le
  intro p
  have err : Tendsto (fun L : ℝ => c * (1 + 2 * radius d / L) ^ d) atTop (𝓝 c) := by
    have t : Tendsto (fun L : ℝ => 2 * radius d / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((t.const_add 1).pow d).const_mul c
  have h₁ : ∀ᶠ L : ℝ in atTop, 0 ≤ p.fraction L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact div_nonneg measureReal_nonneg (by positivity)
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le atTop h₁)
    err.isBoundedUnder_le).trans_eq err.limsup_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hr := radius_pos hd
  exact (p.covered_le hd hL).trans (mul_le_mul_of_nonneg_right
    (h (p.repeatCube hd _ (add_pos hL hr)) rfl) (by positivity))

#print axioms periodize
#print axioms cube_volume
#print axioms Packing.density_bounds
#print axioms Packing.density_le_optimum
#print axioms Packing.covered_le
end Quantitative
