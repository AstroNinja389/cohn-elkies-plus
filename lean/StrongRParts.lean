import StrongRPoles

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def rDen (s y d : ℝ) := (s^2+(d^2-y^2))^2 + (2*s*y)^2

theorem height_min (n : ℕ) : 4 ≤ height n := by unfold height; linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem rDen_pos {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) (n : ℕ) :
    0 < rDen s y (height n) := by
  have hh : 0 < height n^2-y^2 := by nlinarith [height_min n,hy.1,hy.2]
  unfold rDen
  positivity

theorem r_parts {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) (n : ℕ) :
    (rTerm (line y s) n).re =
      1-height n^2*(s^2+(height n^2-y^2))/rDen s y (height n) ∧
    -(rTerm (line y s) n).im = height n^2*(2*s*y)/rDen s y (height n) := by
  let D := line y s ^ 2 + (height n:ℂ)^2
  have he : D.re = s^2+(height n^2-y^2) := by
    simp [D,line_eq,axis,sq,Complex.mul_re]; ring
  have hi : D.im = -(2*s*y) := by
    simp [D,line_eq,axis,sq,Complex.mul_im]; ring
  have hn : Complex.normSq D = rDen s y (height n) := by
    rw [Complex.normSq_apply,he,hi,rDen];ring
  have hp := Complex.normSq_pos.mp (hn.symm ▸ rDen_pos hy s n : 0 < Complex.normSq D)
  have ht : rTerm (line y s) n = 1-(height n:ℂ)^2/D := by
    change line y s ^ 2/D = _
    field_simp
    unfold D
    ring
  rw [ht,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
    Complex.div_re,Complex.div_im,hn,he,hi,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  constructor <;> ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.r_parts
