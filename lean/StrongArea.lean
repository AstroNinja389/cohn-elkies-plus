import StrongOrthogonal

/-! The two last projected lengths obey simultaneous sum and area
constraints. The same residual vector is used in both inequalities. -/
noncomputable section
open Real Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem last_le_sum (x y : V) : ‖away y x‖^2 ≤ ‖x+y‖^2 := by
  have he : x+y = away y x + (1+along y x) • x := by unfold away; module
  rw [he,norm_add_sq_real,real_inner_smul_right,away_perp,mul_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem last_area (x y : V) :
    4*‖x‖^2*‖away y x‖^2 =
      ‖x+y‖^2*‖x-y‖^2 - (‖x‖^2-‖y‖^2)^2 := by
  have h : ‖x‖^2 * (⟪y,x⟫^2 / ‖x‖^2) = ⟪y,x⟫^2 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  rw [away_sq,norm_add_sq_real,norm_sub_sq_real,real_inner_comm y x]
  linarith only [h]

theorem joint_bounds {u w : V} (h : ⟪u,w⟫ = 0) (c d : V) :
    let x := removeTwo c u w
    let y := removeTwo d u w
    let C := ‖away y x‖^2
    C ≤ ‖c+d-(2:ℝ) • u‖^2 ∧
      4*‖x‖^2*C ≤ ‖c+d-(2:ℝ) • u‖^2 * ‖c-d‖^2 := by
  intro x y C
  have h₁ : ‖x+y‖^2 ≤ ‖c+d-(2:ℝ) • u‖^2 := by
    unfold x y
    rw [removeTwo_add, ← removeTwo_translate h (c+d) 2]
    exact removeTwo_le h _
  have h₂ : ‖x-y‖^2 ≤ ‖c-d‖^2 := by
    unfold x y
    rw [removeTwo_sub]
    exact removeTwo_le h _
  refine ⟨(last_le_sum x y).trans h₁,?_⟩
  unfold C
  rw [last_area]
  exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _))

theorem second_le {u w : V} (h : ⟪u,w⟫ = 0) (c : V) {Y Z H : ℝ}
    (hu : ‖u‖^2 = Z) (hc : ‖c‖^2 = Y+Z) (hH : 0 ≤ H)
    (hcu : Z-H/2 ≤ ⟪c,u⟫) :
    ‖removeTwo c u w‖^2 ≤ Y+H := by
  rw [removeTwo_sq h,hc,hu]
  refine (sub_le_self _ (by positivity)).trans ?_
  by_cases hz : 0 < Z
  · have hh : Z-H ≤ ⟪c,u⟫^2/Z := by
      rw [le_div_iff₀ hz]
      nlinarith [sq_nonneg (⟪c,u⟫-Z), mul_le_mul_of_nonneg_right hcu hz.le]
    linarith
  · have he : Z = 0 := le_antisymm (le_of_not_gt hz) (hu ▸ sq_nonneg _)
    rw [he,div_zero]
    linarith

end Quantitative.Code
#print axioms Quantitative.Code.last_area
#print axioms Quantitative.Code.joint_bounds
#print axioms Quantitative.Code.second_le
