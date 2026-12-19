import StrongBoxRatio

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

theorem u_bounds {y : ℝ} (hy : y ∈ depths) :
    y*v y ≤ 1/K*u y ∧ u y ≤ K*y := by
  have ha := mul_nonneg K_pos.le hy.1
  have hb : K*y < π/2 := by
    have hh := mul_le_mul_of_nonneg_left hy.2 K_pos.le
    unfold K at *
    linarith [pi_pos]
  have hh := le_tan ha hb
  rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb⟩)] at hh
  refine ⟨?_,sin_le ha⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ K_pos]
  unfold u v
  linarith

theorem log_part {p : ℝ} (hp : p ≤ 0.04) :
    -log (1-p) ≤ p+1.1*p^2 := by
  have h : 0 < 1-p := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr h)).trans ?_
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ h]
  linarith only [mul_nonneg (show 0 ≤ 0.1-1.1*p by linarith) (sq_nonneg p)]

theorem S_saving {s : ℝ} (hs : s ∈ span) :
    K*s*(1+1.1*(s/2)^2) ≤ 0.75*S s := by
  have hp := span_pos hs
  have hk : K ≤ 1.6 := by unfold K; linarith [pi_lt_d2]
  rcases le_total s 4.5 with hl|hl
  · calc
      _ ≤ (1.6:ℝ)*4.5*(1+1.1*(4.5/2)^2) := by gcongr
      _ ≤ _ := by linarith only [(S_lower hs).1]
  calc
    _ ≤ (1.6:ℝ)*6.25*(1+1.1*(6.25/2)^2) := by have := hs.2; gcongr
    _ ≤ _ := by linarith only [(S_lower hs).2 hl]

theorem part_saving {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    (1+1.1*t s y^2)*u y ≤ (s/2-t s y)*S s := by
  have hp := span_pos hs
  have hu := (trig hy).1
  have hk := (t_range hs hy).1
  have hS := S_pos hs
  have he : 0.75*y ≤ s*(s/2-t s y) := by
    unfold t d
    field_simp
    nlinarith [hy.1,hy.2]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ s*((1+1.1*(s/2)^2)*(K*y)) := by gcongr; exact (t_range hs hy).2; exact (u_bounds hy).2
    _ = K*s*(1+1.1*(s/2)^2)*y := by ring
    _ ≤ 0.75*S s*y := mul_le_mul_of_nonneg_right (S_saving hs) hy.1
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he hS.le]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.part_saving
#print axioms Quantitative.Rectangle.log_part
