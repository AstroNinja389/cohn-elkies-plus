import StrongBoxCoordinates

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

def part (s y : ℝ) := t s y*u y/S s

theorem t_range {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    0 ≤ t s y ∧ t s y ≤ s/2 := by
  have hp := span_pos hs
  unfold t d
  constructor
  · exact div_nonneg (by nlinarith [hs.1,hy.2]) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hy.1,hy.2]

theorem part_range {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    0 ≤ part s y ∧ part s y ≤ 0.04 := by
  have ht := t_range hs hy
  obtain ⟨hl,hu,hv⟩ := trig hy
  have hp := S_pos hs
  unfold part
  refine ⟨div_nonneg (mul_nonneg ht.1 hl) hp.le,?_⟩
  rw [div_le_iff₀ hp]
  linarith only [mul_le_of_le_one_right ht.1 (hu.trans hv),ht.2,hs.2,(S_lower hs).1]

theorem real_factor {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    (Z (point s y)).re = (2*S s*s*(1-part s y))/(d s y*(C s+v y)) := by
  rw [real_point hs hy]
  congr 1
  unfold part t
  have hp := S_pos hs
  have h := span_pos hs
  field_simp

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.part_range
#print axioms Quantitative.Rectangle.real_factor
