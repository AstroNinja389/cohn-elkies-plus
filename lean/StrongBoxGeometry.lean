import StrongThetaCurve
import StrongHFormula
import StrongStripPositive

/-! Real coordinates on the rectangle of the theta deformation. -/
noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Rectangle

def K := π/2
def S (s : ℝ) := sinh (K*s)
def C (s : ℝ) := cosh (K*s)
def u (y : ℝ) := sin (K*y)
def v (y : ℝ) := cos (K*y)
def d (s y : ℝ) := s^2+y^2
def t (s y : ℝ) := (d s y-2*y)/(2*s)
def point (s y : ℝ) := Path.xy s (-y)
def span := Icc (3.64:ℝ) 6.25
def depths := Icc (0:ℝ) (1/2)

theorem K_pos : 0 < K := by unfold K; positivity

theorem point_strip {y : ℝ} (hy : y ∈ depths) (s : ℝ) : point s y ∈ strip := by
  simp only [point,strip,mem_ofPred_eq,Path.xy_im,abs_neg,abs_of_nonneg hy.1]
  linarith [hy.2]

theorem point_ne {s : ℝ} (hs : s ∈ span) (y : ℝ) : point s y ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [point,Path.xy_re,Complex.zero_re] at he
  linarith [hs.1]

theorem span_pos {s : ℝ} (hs : s ∈ span) : 0 < s := by linarith [hs.1]

theorem d_pos {s : ℝ} (hs : s ∈ span) (y : ℝ) : 0 < d s y := by
  have := span_pos hs
  unfold d
  positivity

theorem S_lower {s : ℝ} (hs : s ∈ span) :
    100 ≤ S s ∧ (4.5 ≤ s → 400 ≤ S s) := by
  have hk : 1.57 ≤ K := by unfold K; linarith [pi_gt_d2]
  have hx := mul_le_mul_of_nonneg_right hk (span_pos hs).le
  have hl : exp (-(K*s)) ≤ 1 := exp_le_one_iff.mpr (by linarith [hs.1])
  unfold S
  rw [Real.sinh_eq]
  constructor
  · have he := (Angle.exp_nat_lower 5).trans
      (exp_le_exp.mpr (show ((5:ℕ):ℝ) ≤ K*s-0.6 by push_cast; linarith [hs.1]))
    have hh := mul_le_mul he (add_one_le_exp (0.6:ℝ)) (by norm_num) (exp_pos _).le
    rw [← exp_add,sub_add_cancel] at hh
    linarith
  intro ht
  have he := (Angle.exp_nat_lower 7).trans
    (exp_le_exp.mpr (show ((7:ℕ):ℝ) ≤ K*s by push_cast; linarith))
  linarith

theorem trig {y : ℝ} (hy : y ∈ depths) : 0 ≤ u y ∧ u y ≤ v y ∧ v y ≤ 1 := by
  have h₀ := mul_nonneg K_pos.le hy.1
  have h₁ : K*y ≤ π/4 := by
    have hh := mul_le_mul_of_nonneg_left hy.2 K_pos.le
    unfold K at *
    linarith
  refine ⟨sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [pi_pos]),?_,cos_le_one _⟩
  unfold u v
  rw [← cos_pi_div_two_sub]
  exact cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [pi_pos]) (by linarith)

theorem S_pos {s : ℝ} (hs : s ∈ span) : 0 < S s := by linarith [(S_lower hs).1]

theorem C_ge (s : ℝ) : S s ≤ C s := by
  unfold S C
  rw [sinh_eq,cosh_eq]
  linarith [exp_pos (-(K*s))]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.S_lower
#print axioms Quantitative.Rectangle.trig
