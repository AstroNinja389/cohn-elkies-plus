import StrongFirstClass
import Mathlib.Tactic.Module

/-! Eliminating one or two orthogonal directions, allowing a zero
direction. In that case the coefficient is zero. -/
noncomputable section
open Real Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def along (x u : V) := ⟪x,u⟫ / ‖u‖^2
def away (x u : V) := x - along x u • u
def removeTwo (x u w : V) := away x u - along x w • w

theorem along_mul (x u : V) : along x u * ‖u‖^2 = ⟪x,u⟫ := by
  by_cases hu : u = 0
  · simp [hu]
  · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))

theorem away_perp (x u : V) : ⟪away x u,u⟫ = 0 := by
  rw [away,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    along_mul,sub_self]

theorem away_sq (x u : V) : ‖away x u‖^2 = ‖x‖^2 - ⟪x,u⟫^2/‖u‖^2 := by
  rw [away,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs, sq (along x u), mul_assoc, along_mul]
  unfold along
  ring

theorem removeTwo_sq {u w : V} (h : ⟪u,w⟫ = 0) (x : V) :
    ‖removeTwo x u w‖^2 = ‖x‖^2 - ⟪x,u⟫^2/‖u‖^2 - ⟪x,w⟫^2/‖w‖^2 := by
  have he : ⟪away x u,w⟫ = ⟪x,w⟫ := by
    rw [away,inner_sub_left,real_inner_smul_left,h,mul_zero,sub_zero]
  have hw : along x w = along (away x u) w := by unfold along; rw [he]
  unfold removeTwo
  rw [hw]
  exact (away_sq (away x u) w).trans (by rw [he,away_sq])

theorem removeTwo_le {u w : V} (h : ⟪u,w⟫ = 0) (x : V) :
    ‖removeTwo x u w‖^2 ≤ ‖x‖^2 := by
  rw [removeTwo_sq h]
  exact le_trans (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))

theorem removeTwo_sub (x y u w : V) :
    removeTwo x u w - removeTwo y u w = removeTwo (x-y) u w := by
  simp only [removeTwo,away,along,inner_sub_left,sub_div]
  module

theorem removeTwo_add (x y u w : V) :
    removeTwo x u w + removeTwo y u w = removeTwo (x+y) u w := by
  simp only [removeTwo,away,along,inner_add_left,add_div]
  module

theorem removeTwo_translate {u w : V} (h : ⟪u,w⟫ = 0) (x : V) (r : ℝ) :
    removeTwo (x-r • u) u w = removeTwo x u w := by
  by_cases hu : u = 0
  · simp [hu]
  have he : along (x-r • u) u = along x u - r := by
    rw [along,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sub_div,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),along]
  have hw : along (x-r • u) w = along x w := by
    rw [along,inner_sub_left,real_inner_smul_left,h,mul_zero,sub_zero,along]
  unfold removeTwo away
  rw [he,hw]
  module

end Quantitative.Code
#print axioms Quantitative.Code.away_sq
#print axioms Quantitative.Code.removeTwo_sq
#print axioms Quantitative.Code.removeTwo_translate
