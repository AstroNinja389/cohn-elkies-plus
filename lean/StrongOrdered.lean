import StrongResiduals

/-! Geometric reduction for the two counts. No restriction on the
rank of the quadruple is made. -/
noncomputable section
open Real Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Ordered (u w c d : V) (Y Z H : ℝ) : Prop where
  center : ‖u‖^2 = Z
  half : ‖w‖^2 = Y
  orthogonal : ⟪u,w⟫ = 0
  third : ‖c‖^2 = Y+Z
  difference : ‖c-d‖^2 = 4*Y
  error : ‖c+d-(2:ℝ) • u‖^2 = 4*H
  chooseC : Z-H/2 ≤ ⟪c,u⟫
  chooseW : 0 ≤ ⟪c,u⟫*⟪c,w⟫
  nonzero : 0 < Y+Z

variable {u w c d : V} {Y Z H : ℝ}

theorem Ordered.leading (h : Ordered u w c d Y Z H) :
    Leading (matrix (four u w c d)) Y Z ⟪c,u⟫ ⟪c,w⟫ := by
  have he : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans h.orthogonal
  constructor
  · change ⟪u+w,u+w⟫ = _
    rw [real_inner_self_eq_norm_sq,norm_add_sq_real,h.center,h.half,h.orthogonal]; ring
  · change ⟪u-w,u-w⟫ = _
    rw [real_inner_self_eq_norm_sq,norm_sub_sq_real,h.center,h.half,h.orthogonal]; ring
  · exact (real_inner_self_eq_norm_sq c).trans h.third
  · change ⟪u+w,u-w⟫ = _
    rw [inner_add_left,inner_sub_right,inner_sub_right,h.orthogonal,he,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.center,h.half]
    ring
  · change ⟪u+w,c⟫ = _
    rw [real_inner_comm c,inner_add_right]
  · exact inner_add_right _ _ _
  · change ⟪u-w,c⟫ = _
    rw [real_inner_comm c,inner_sub_right]
  · exact inner_sub_right _ _ _

theorem Ordered.first (h : Ordered u w c d Y Z H) :
    form (matrix (four u w c d)) (firstVector u w) (firstVector u w) = A Y Z := by
  rw [length_eq,first_eq,away_sq, norm_sub_sq_real,norm_add_sq_real,
    h.center,h.half,h.orthogonal,real_inner_comm (u+w)]
  have he : ⟪u+w,u-w⟫ = Z-Y := h.leading.ab
  rw [he,A]
  have hx := h.nonzero
  rw [show Z+2*0+Y = Y+Z by ring]
  field_simp
  ring

theorem Ordered.second (h : Ordered u w c d Y Z H) :
    form (matrix (four u w c d)) (secondVector u w c) (secondVector u w c) =
      residual Y Z ⟪c,u⟫ ⟪c,w⟫ := by
  rw [length_eq,second_eq,removeTwo_sq h.orthogonal,h.third,h.center,h.half,Angle.residual]

def lastSq (u w c d : V) := ‖away (removeTwo d u w) (removeTwo c u w)‖^2

theorem Ordered.bounds (h : Ordered u w c d Y Z H) :
    let B := residual Y Z ⟪c,u⟫ ⟪c,w⟫
    let C := lastSq u w c d
    0 ≤ B ∧ 0 ≤ C ∧ B ≤ Y+H ∧ C ≤ 4*H ∧ B*C ≤ 4*H*Y := by
  have hh : 0 ≤ H := by linarith [h.error,sq_nonneg (‖c+d-(2:ℝ) • u‖)]
  have hb : residual Y Z ⟪c,u⟫ ⟪c,w⟫ = ‖removeTwo c u w‖^2 :=
    h.second.symm.trans (by rw [length_eq,second_eq])
  obtain ⟨hl,ha⟩ := joint_bounds h.orthogonal c d
  rw [h.error] at hl ha
  rw [h.difference] at ha
  simp only [hb,lastSq]
  exact ⟨sq_nonneg _,sq_nonneg _,second_le h.orthogonal c h.center h.third hh h.chooseC,
    hl,by linarith only [ha]⟩

end Quantitative.Code
#print axioms Quantitative.Code.Ordered.leading
#print axioms Quantitative.Code.Ordered.first
#print axioms Quantitative.Code.Ordered.second
#print axioms Quantitative.Code.Ordered.bounds
