import StrongZPoles

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def Rpart (a s : ℝ) := a/(a^2+s^2)
def Jpart (a s : ℝ) := s/(a^2+s^2)

theorem part_plus (a y s : ℝ) :
    (↑a+line y s*I:ℂ) = ↑(a+y)+↑s*I := by
  rw [line_eq,axis]
  push_cast
  linear_combination -(y:ℂ)*Complex.I_sq

theorem part_minus (a y s : ℝ) :
    (↑a-line y s*I:ℂ) = ↑(a-y)-↑s*I := by
  rw [line_eq,axis]
  push_cast
  linear_combination (y:ℂ)*Complex.I_sq

theorem term_re (y s : ℝ) (n : ℕ) :
    (term (line y s) n).re = 4/π*((1+2/pole n)*Rpart (pole n+y) s -
      (1-2/pole n)*Rpart (pole n-y) s) := by
  unfold term
  dsimp only
  rw [part_plus,part_minus]
  simp [Complex.mul_re,Complex.div_re,Complex.normSq_apply,Rpart,sq]
  have hp : 0 < pole n := by linarith [pole_min n]
  field_simp

theorem term_im (y s : ℝ) (n : ℕ) :
    -(term (line y s) n).im = 4/π*((1+2/pole n)*Jpart (pole n+y) s +
      (1-2/pole n)*Jpart (pole n-y) s) := by
  unfold term
  dsimp only
  rw [part_plus,part_minus]
  simp [Complex.mul_im,Complex.div_im,Complex.normSq_apply,Jpart,sq]
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.term_re
#print axioms Quantitative.Saddle.term_im
