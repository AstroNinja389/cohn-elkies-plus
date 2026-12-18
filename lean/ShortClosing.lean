import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Final comparison in the short paper, X = P². The result is uniform in the
implicit constant C of the two spherical error bounds. The two analytic
estimates on the energy rate remain explicit hypotheses.
-/
noncomputable section
open Real
namespace ShortClosing

def u (X k : ℝ) := π / (4 * X * k)
def Q (X k b : ℝ) := (b^2 + (u X k)^2) / (2 * u X k)
def err (C X k : ℝ) :=
  C * X * (exp (-(16 * X / 3)) + k * exp (-(32 * X / 5)))

lemma gap {X b : ℝ} (hX : 1 ≤ X) (hb : 0 < b) (h : b = tanh (2*X*b)) :
    1/2 ≤ b ∧ exp (-(4*X)) ≤ 1-b := by
  rw [tanh_eq] at h
  have h1 : (1-b) * exp (4*X*b) = 1+b := by
    have hh := (eq_div_iff (by positivity :
      exp (2*X*b) + exp (-(2*X*b)) ≠ 0)).mp h
    have he : exp (2*X*b) * exp (-(2*X*b)) = 1 := by rw [← exp_add]; simp
    rw [show exp (4*X*b) = exp (2*X*b) * exp (2*X*b) by
      rw [← exp_add]; congr 1; ring]
    linear_combination -exp (2*X*b) * hh + (b+1) * he
  have h2 : 0 < 1-b := pos_of_mul_pos_left (h1.symm ▸ (by linarith : 0 < 1+b))
    (exp_pos _).le
  constructor
  · have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (4*X*b)) h2.le
    rw [h1] at h3
    have h4 : 4*b ≤ 4*X*b := by nlinarith
    by_contra! hn
    nlinarith [mul_pos hb (show 0 < 1/2-b by linarith), mul_le_mul_of_nonneg_left h4 h2.le]
  · rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    have hm : exp (4*X*b) ≤ exp (4*X) := exp_le_exp.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hm h2.le]

lemma exp_square {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ exp (2*x) := by
  rw [show 2*x = x+x by ring, exp_add, sq]
  have h : x ≤ exp x := by linarith [add_one_le_exp x]
  exact mul_self_le_mul_self hx h

lemma error_bound {X C k : ℝ} (hX : 0 < X) (hC : 0 ≤ C) (hCX : 600*C ≤ X)
    (hk : k ≤ 2 * exp (2*X)) : err C X k ≤ exp (-(4*X))/8 := by
  have hm : exp (-(16*X/3)) + k * exp (-(32*X/5)) ≤ 3 * exp (-(22*X/5)) := by
    have hm1 : exp (-(16*X/3)) ≤ exp (-(22*X/5)) := exp_le_exp.mpr (by linarith)
    have hm2 := mul_le_mul_of_nonneg_right hk (exp_pos (-(32*X/5))).le
    rw [mul_assoc 2, ← exp_add, show 2*X + -(32*X/5) = -(22*X/5) by ring] at hm2
    linarith
  have hlarge : 24 * C * X ≤ exp (2*X/5) := by
    have h1 := exp_square (show 0 ≤ X/5 by positivity)
    rw [show 2*(X/5) = 2*X/5 by ring] at h1
    nlinarith [mul_le_mul_of_nonneg_right hCX hX.le]
  unfold err
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C*X)).trans ?_
  have h2 := mul_le_mul_of_nonneg_right hlarge (exp_pos (-(22*X/5))).le
  rw [← exp_add, show 2*X/5 + -(22*X/5) = -(4*X) by ring] at h2
  linarith

lemma log_cancel {X k b : ℝ} (hX : 0 < X) (hk : 0 < k) (hb : 0 < b) :
    1/2 + 1/2 * log (Q X k b/b) - 1/2 * log (exp 1/(2*u X k)) =
      1/2 * log (b + (u X k)^2/b) := by
  have hu : 0 < u X k := by unfold u; positivity
  have hQ : 0 < Q X k b := by unfold Q; positivity
  have heq : b + (u X k)^2/b = Q X k b/b * (2*u X k) := by
    unfold Q
    field_simp
  rw [heq, log_mul (by positivity) (by positivity),
      log_div (exp_pos 1).ne' (by positivity), log_exp]
  ring

lemma small_u {X k b : ℝ} (hX : 4 ≤ X) (hK : exp (2*X) ≤ k) (hb : 1/2 ≤ b) :
    (u X k)^2/b ≤ exp (-(4*X))/4 := by
  have hk := lt_of_lt_of_le (exp_pos _) hK
  have hx : 0 < X := by linarith
  have hu : 0 < u X k := by unfold u; positivity
  have hub : u X k ≤ exp (-(2*X))/4 := by
    unfold u
    rw [exp_neg, ← one_div]
    field_simp
    rw [mul_comm X 2]
    nlinarith [mul_lt_mul_of_pos_right pi_lt_four (exp_pos (2*X)), mul_le_mul_of_nonneg_left hK hx.le]
  have he : exp (-(2*X)) ^ 2 = exp (-(4*X)) := by
    rw [sq, ← exp_add]; congr 1; ring
  rw [div_le_iff₀ (by linarith : 0 < b)]
  have hu2 := pow_le_pow_left₀ hu.le hub 2
  rw [div_pow, he] at hu2
  nlinarith [exp_pos (-(4*X)), mul_le_mul_of_nonneg_left hb (exp_pos (-(4*X))).le]


/-- The Gaussian outside β ≤ P⁻² costs more than the full main term. -/
lemma tail {X k b : ℝ} (hX : 300 ≤ X) (hK : exp (2*X) ≤ k)
    (hK' : k ≤ 2*exp (2*X)) (hb : 1/2 ≤ b) :
    1/2 * log (exp 1 / (2 * u X k)) < Q X k b / (π * X^2) := by
  have hx : 0 < X := by linarith
  have hk := lt_of_lt_of_le (exp_pos _) hK
  have hu : 0 < u X k := by unfold u; positivity
  have kl : 64 * X^2 < k := by
    have hex : 2*X/3 ≤ exp (2*X/3) := by linarith [add_one_le_exp (2*X/3)]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*X/3) hex 3
    rw [← exp_natCast_mul] at hh
    rw [show (↑(3:ℕ) : ℝ)*(2*X/3) = 2*X by push_cast; ring] at hh
    nlinarith [mul_le_mul_of_nonneg_right hX (sq_nonneg X), sq_pos_of_pos hx]
  have h1 : log (exp 1 / (2 * u X k)) ≤ 4*X := by
    have hm : exp 1 / (2 * u X k) ≤ exp 1 * (X*k) := by
      unfold u
      field_simp
      linarith [pi_gt_three]
    refine (log_le_log (by positivity) hm).trans ?_
    have hl := log_le_log hk hK'
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hl
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul hx.ne' hk.ne']
    linarith [log_le_sub_one_of_pos hx, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 : X*k/8 ≤ Q X k b := by
    have hr : X*k*u X k < 1 := by
      unfold u
      field_simp
      linarith [pi_lt_four]
    unfold Q
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u X k)]
  rw [lt_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ π * X^2 by positivity)
  linarith [mul_lt_mul_of_pos_left kl hx, mul_lt_mul_of_pos_right pi_lt_four
    (show 0 < X^3 by positivity)]

/-- Conditional contradiction with any error constant, for all sufficiently large
X and every k in the range used by the iterated box inequality. R is the log
Gaussian energy rate per dimension, in the limit along a subsequence. -/
theorem no_common_rate {X k b C R : ℝ} (hX : 300 ≤ X) (hC : 0 ≤ C) (hCX : 600*C ≤ X)
    (hK : exp (2*X) ≤ k) (hK' : k ≤ 2 * exp (2*X))
    (hb : 0 < b) (h : b = tanh (2*X*b))
    (analytic : 0 ≤ 1/2 + 1/2 * log (Q X k b/b) + R)
    (geometric : R ≤ max (-(Q X k b / (π * X^2)))
      (-(1/2) * log (exp 1 / (2 * u X k)) + err C X k)) : False := by
  have hx : 0 < X := by linarith
  have hk := lt_of_lt_of_le (exp_pos _) hK
  obtain ⟨hl, hh⟩ := gap (by linarith : 1 ≤ X) hb h
  have he := error_bound hx hC hCX hK'
  have hu := small_u (by linarith : 4 ≤ X) hK hl
  have hcancel := log_cancel hx hk hb
  have hlog := log_le_sub_one_of_pos (show 0 < b + (u X k)^2 / b by positivity)
  rcases le_max_iff.mp geometric with ht | hr
  · linarith [tail hX hK hK' hl, exp_pos (-(4*X))]
  · linarith [exp_pos (-(4*X))]

#print axioms gap
#print axioms error_bound
#print axioms small_u
#print axioms log_cancel
#print axioms tail
#print axioms no_common_rate
end ShortClosing
