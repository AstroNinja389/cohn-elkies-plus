import StrongVolume

/-! A packing has no periodicity hypothesis. A finite truncation can be repeated
on a cubic lattice by leaving one diameter between consecutive boxes. -/
noncomputable section
open Real MeasureTheory Metric Filter
namespace Quantitative

structure Packing (d : ℕ) where
  centers : Set (Space d)
  sep : centers.Pairwise fun x y => 2 * radius d ≤ dist x y

def cube (d : ℕ) (L : ℝ) : Set (Space d) := {x | ∀ i, |x i| ≤ L}

variable {d : ℕ}

theorem cube_bounded (d : ℕ) (L : ℝ) : Bornology.IsBounded (cube d L) := by
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨√(∑ _i : Fin d, L ^ 2), ?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

theorem radius_pos (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

theorem Packing.finite_in_cube (p : Packing d) (hd : 0 < d) (L : ℝ) :
    (cube d L ∩ p.centers).Finite := by
  have hr : 0 < 2 * radius d := mul_pos two_pos (radius_pos hd)
  have disc : IsDiscrete p.centers := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx =>
      ⟨ball x (2 * radius d), isOpen_ball, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, h⟩
      exact show y = x from by
        by_contra hne
        exact (p.sep h hx hne).not_gt (mem_ball.mp hy)
    · rintro rfl
      exact ⟨mem_ball_self hr, hx⟩
  exact Metric.finite_isBounded_inter_isClosed disc (cube_bounded d L)
    (Metric.isClosed_of_pairwise_le_dist hr p.sep)

def shift (a : ℝ) (z : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 fun i => a * (z i : ℝ)

/-- The condition includes pairs of different translates of the same center.
An empty cell has intensity zero and never enters a dense sequence. -/
structure Cell where
  dim : ℕ
  positive : 0 < dim
  side : ℝ
  side_pos : 0 < side
  sites : Finset (Space dim)
  sep : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z : Fin dim → ℤ, x ≠ y ∨ z ≠ 0 →
    2 * radius dim ≤ ‖x - y + shift side z‖

def Cell.intensity (p : Cell) : ℝ := p.sites.card / p.side ^ p.dim

theorem Cell.intensity_nonneg (p : Cell) : 0 ≤ p.intensity :=
  div_nonneg (by positivity) (pow_nonneg p.side_pos.le _)

theorem separated_translates {L : ℝ} (hL : 0 < L) {x y : Space d}
    (hx : x ∈ cube d L) (hy : y ∈ cube d L) {z : Fin d → ℤ} (hz : z ≠ 0) :
    2 * radius d ≤ ‖x - y + shift (2 * (L + radius d)) z‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs]
  change 2 * radius d ≤ |x i - y i + 2 * (L + radius d) * (z i : ℝ)|
  have hr : 0 ≤ radius d := by unfold radius; positivity
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hx i)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hy i)
  rcases lt_or_gt_of_ne hi with h | h
  · have hn : (z i : ℝ) ≤ -1 := by exact_mod_cast (show z i ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * (L + radius d) by positivity)
    linarith [neg_le_abs (x i - y i + 2 * (L + radius d) * (z i : ℝ))]
  · have hn : (1 : ℝ) ≤ z i := by exact_mod_cast (show 1 ≤ z i by omega)
    have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * (L + radius d) by positivity)
    linarith [le_abs_self (x i - y i + 2 * (L + radius d) * (z i : ℝ))]

def Packing.repeatCube (p : Packing d) (hd : 0 < d) (L : ℝ) (hL : 0 < L) : Cell where
  dim := d
  positive := hd
  side := 2 * (L + radius d)
  side_pos := by have := radius_pos hd; positivity
  sites := (p.finite_in_cube hd L).toFinset
  sep := by
    intro x hx y hy z h
    obtain ⟨hx, hx'⟩ := (p.finite_in_cube hd L).mem_toFinset.mp hx
    obtain ⟨hy, hy'⟩ := (p.finite_in_cube hd L).mem_toFinset.mp hy
    by_cases hz : z = 0
    · have hxy : 2 * radius d ≤ dist x y := p.sep hx' hy' (h.resolve_right (not_not.mpr hz))
      rw [dist_eq_norm] at hxy
      have hz' : shift (2 * (L + radius d)) z = 0 := by ext; simp [hz, shift]
      rwa [hz', add_zero]
    · exact separated_translates hL hx hy hz

#print axioms Packing.finite_in_cube
#print axioms separated_translates
#print axioms Packing.repeatCube
end Quantitative
