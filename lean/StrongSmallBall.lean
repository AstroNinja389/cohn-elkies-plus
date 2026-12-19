import StrongRightAngle

/-! The last projected list has zero exponential rate at squared radius
one half, uniformly under small losses of radius and separation. -/
noncomputable section
open Real MeasureTheory Module Filter Metric
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def direction (v : V) (hv : 0 < ‖v‖) : UnitSphere V :=
  ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne'])⟩

theorem direction_dot {v w : V} (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    dot (direction v hv) (direction w hw) = ⟪v,w⟫ / (‖v‖*‖w‖) := by
  change ⟪‖v‖⁻¹ • v,‖w‖⁻¹ • w⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem direction_diag {v : V} (hv : 0 < ‖v‖) :
    dot (direction v hv) (direction v hv) = 1 := by
  rw [direction_dot,real_inner_self_eq_norm_sq, sq, div_self (by positivity)]

variable {ι : Type} {δ a η : ℝ}

theorem separate_directions [Nontrivial ι] (v : ι → V) (ha : 0 < a)
    (hd : δ ≤ 0.01) (hd' : 50*δ ≤ a)
    (hv : ∀ i, ‖v i‖^2 ≤ 1/2+δ)
    (hs : ∀ i j, i ≠ j → 1-δ ≤ ‖v i-v j‖^2) :
    ∃ x : ι → UnitSphere V, Separated dot a x := by
  have hn (i : ι) : 0.2 ≤ ‖v i‖ := by
    obtain ⟨j,hj⟩ := exists_ne i
    have hu : ‖v j‖ ≤ 0.75 := by nlinarith [hv j]
    have hl : 0.95 ≤ ‖v i - v j‖ := by
      nlinarith [norm_nonneg (v i-v j),hs i j hj.symm]
    linarith [norm_sub_le (v i) (v j)]
  have hp (i : ι) : 0 < ‖v i‖ := by linarith [hn i]
  refine ⟨fun i => direction _ (hp i),fun i => direction_diag _,?_⟩
  intro i j hij
  rw [direction_dot, div_le_iff₀ (mul_pos (hp i) (hp j))]
  have hh := hs i j hij
  rw [norm_sub_sq_real] at hh
  have h₁ : 0.04 ≤ ‖v i‖*‖v j‖ := by
    nlinarith [mul_le_mul (hn i) (hn j) (by norm_num) (hp i).le]
  linarith only [hh, hv i, hv j, hd', ha, mul_le_mul_of_nonneg_left h₁ ha.le]

def BallBound (m : ℕ) (δ η : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → Space m),
    (∀ i, ‖v i‖^2 ≤ 1/2+δ) →
    (∀ i j, i ≠ j → 1-δ ≤ ‖v i-v j‖^2) →
    (Fintype.card I : ℝ) ≤ exp (dim m * η)

theorem small_ball (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, BallBound m δ η := by
  obtain ⟨a,ha,hu⟩ := right_angle hη
  refine ⟨min 0.01 (a/50), by positivity, ?_⟩
  filter_upwards [hu] with m hm
  intro I _ v hv hs
  rcases subsingleton_or_nontrivial I with hI | hI
  · have hh : (Fintype.card I : ℝ) ≤ 1 := by exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr hI
    exact hh.trans (Real.one_le_exp_iff.mpr (mul_pos (dim_pos m) hη).le)
  obtain ⟨x,hx⟩ := separate_directions v ha (min_le_left _ _)
    (by linarith [min_le_right (0.01:ℝ) (a/50)]) hv hs
  exact hm x hx

end Quantitative.Code
#print axioms Quantitative.Code.direction_dot
#print axioms Quantitative.Code.separate_directions
#print axioms Quantitative.Code.small_ball
