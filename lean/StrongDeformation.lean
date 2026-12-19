import StrongRectangle

/-! The two vertical and the bottom segment of the positive contour
in Proposition 3. Rates here are in units of one millionth, with
k equal to λ times one millionth. -/
noncomputable section
open Real Set
namespace Quantitative.Rectangle

variable {f : ℂ → ℂ} {k ε : ℝ} {z : ℂ}

theorem EdgeBounds.vertical (h : EdgeBounds f k ε) (hk : 0 ≤ k)
    (hz : z ∈ box) {p : ℝ}
    (hs : (z.re = 4.3 ∧ p ≤ 255*(-z.im)+1e-40) ∨
          (z.re = 5.3 ∧ p ≤ 74*(-z.im)+1e-40)) :
    exp (k*p) * ‖f z‖ ≤ exp (k*(-15*(-z.im)+1e-40+ε)) := by
  have hy : 0 ≤ -z.im := by linarith [hz.2.2]
  have hu : -z.im ≤ 1/2 := by linarith [hz.2.1]
  rcases hs with ⟨hl,hh⟩ | ⟨hr,hh⟩
  · have ht := h.interior_bound (u := 2495) (v := 500) hk (by norm_num [line])
      (by norm_num [line]) (fun s => le_max_left (A s) (B s)) hz
    refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,← mul_add,hl]
    apply mul_le_mul_of_nonneg_left _ hk
    unfold exponent line
    linarith only [hy,hh,left_comparison hy hu]
  · have ht := h.interior_bound (u := 607) (v := 104) hk (by norm_num [line])
      (by norm_num [line]) (fun s => le_max_right (A s) (B s)) hz
    refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,← mul_add,hr]
    apply mul_le_mul_of_nonneg_left _ hk
    unfold exponent line
    linarith only [hy,hh,right_comparison hy hu]

theorem EdgeBounds.horizontal (h : EdgeBounds f k ε) (hk : 0 ≤ k)
    (hz : z ∈ box) (hy : z.im = -1/2) (hs : z.re ≤ 5.3) {p : ℝ}
    (hp : p ≤ 62) (hp' : 5.2 ≤ z.re → p ≤ 32) :
    exp (k*p) * ‖f z‖ ≤ exp (k*(-1+ε)) := by
  refine (mul_le_mul_of_nonneg_left (h.deep z hz hy) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hk
  have hb := le_max_right (A z.re) (B z.re)
  unfold B line at *
  rcases le_total z.re 5.2 with he | he
  · linarith
  · linarith [hp' he]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.EdgeBounds.vertical
#print axioms Quantitative.Rectangle.EdgeBounds.horizontal
