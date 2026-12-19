import StrongTaylor

/-! The last optimization in Proposition 1. The scalar d₀ is the
smaller normalized projected radius squared, capped at one. -/
noncomputable section
open Real
namespace Quantitative.Angle

theorem monotone_sq {a t p : ℝ} (ha : 0 < a) (ht : a ≤ t) (hp : 2 ≤ a*p) :
    t^2 * exp (-t*p) ≤ a^2 * exp (-a*p) := by
  have hh : t ≤ a * exp ((t-a)*p/2) := by
    have h₁ := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ht)
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-a)*p/2)) ha.le
    linarith
  have hh' := pow_le_pow_left₀ (ha.le.trans ht) hh 2
  refine (mul_le_mul_of_nonneg_right hh' (exp_pos _).le).trans_eq ?_
  rw [mul_pow, mul_assoc, ← exp_natCast_mul, ← exp_add]
  push_cast
  ring_nf

theorem small_diagonal {p : ℝ} (hp : 0 < p) (h : entropy p < 0.042) : 0.73 < p := by
  by_contra! hle
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.27 by norm_num)
    (show (0.27:ℝ) ≤ 1-p by linarith) 2
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.27 by norm_num)
    (show (0.27:ℝ) ≤ 1-p by linarith) 3
  linarith [entropy_lower hp (by linarith)]

variable {p t : ℝ}

theorem first_range (ht : 8.875 ≤ t) (hp : 0.73 ≤ p) (hu : p ≤ 0.78) :
    8.2 * exp (-t*p) - entropy p / 2 ≤ 0 := by
  have h := (exp_le_exp.mpr (show -t*p ≤ -6.47875 by nlinarith)).trans exp_low
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.22 by norm_num)
    (show (0.22:ℝ) ≤ 1-p by linarith) 2
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.22 by norm_num)
    (show (0.22:ℝ) ≤ 1-p by linarith) 3
  linarith [entropy_lower (show 0 < p by linarith) (by linarith)]

theorem second_range (ht : 8.875 ≤ t) (hp : 0.78 ≤ p) (hu : p ≤ 0.92) :
    4.6 * exp (-t*p) - entropy p / 2 ≤ 0 := by
  have hi := exp_le_exp.mpr (show -t*p ≤ -8.875*p by nlinarith)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-8.875*(0.92-p)))
    (exp_pos (-8.875*p)).le
  rw [← exp_add, show -8.875*p + -8.875*(0.92-p) = -8.165 by ring] at he
  have hh := mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr (show -8.875*p ≤ -6.9225 by linarith)).trans exp_middle)
    (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (sq_nonneg (0.92-p)) (show 0 ≤ 1-p+2*0.08 by linarith)
  linarith only [entropy_lower (show 0 < p by linarith) (by linarith),
    exp_upper, hi, he, hh, h₂, sq_nonneg (0.92-p), hu]

theorem third_range (ht : 8.875 ≤ t) (hp : 0.92 ≤ p) (hu : p ≤ 1) :
    4.16 * exp (-t*p) - entropy p / 2 ≤ 4.4 * exp (-t) := by
  have ht' : 0 < t := by linarith
  have h₁ := monotone_sq (by norm_num : (0:ℝ) < 8.875) ht
    (show 2 ≤ 8.875*p by linarith)
  have h₂ := (exp_le_exp.mpr (show -8.875*p ≤ -8.165 by linarith)).trans exp_upper
  have h₃ : t^2 * exp (-t*p) ≤ 0.0225 := by linarith only [h₁,h₂]
  have hi := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (1-p))
  have hr := mul_le_mul_of_nonneg_left (exp_remainder
    (mul_nonneg ht'.le (sub_nonneg.mpr hu))) (exp_pos (-t*p)).le
  rw [mul_add, ← mul_assoc, mul_right_comm, ← exp_add,
    show -t*p + -(t*(1-p)) = -t by ring] at hr
  have h₄ : 4.16 * exp (-t*p) - entropy p / 2 ≤
      4.16 * exp (-t) + (4.16*t*exp (-t))*(1-p) - 0.2*(1-p)^2 := by
    linarith only [hr, hi, sq_nonneg (1-p), entropy_lower (show 0 < p by linarith) hu,
      pow_nonneg (sub_nonneg.mpr hu) 3]
  have hend := monotone_sq (by norm_num : (0:ℝ) < 8.875) ht
    (by norm_num : (2:ℝ) ≤ 8.875*1)
  rw [mul_one, mul_one] at hend
  have hb : (4.16*t*exp (-t))^2 ≤ 0.192 * exp (-t) := by
    have hh : t^2 * exp (-t) ≤ 0.01103 := by linarith only [hend, exp_endpoint]
    nlinarith only [mul_le_mul_of_nonneg_right hh (exp_pos (-t)).le, exp_pos (-t)]
  linarith only [h₄, hb, sq_nonneg (4.16*t*exp (-t) - 0.4*(1-p))]


/-- Bounds from (5) at the three thresholds used in §3, with input
equal to squared radius. -/
structure Remainder (g : ℝ → ℝ) : Prop where
  low : ∀ x, 0.61 ≤ x → g x ≤ 4.1 * exp (-8*x)
  middle : ∀ x, 0.83 ≤ x → g x ≤ 2.3 * exp (-8*x)
  high : ∀ x, 1.02 ≤ x → g x ≤ 2.08 * exp (-8*x)

private theorem pair_upper {x y T b : ℝ} {g : ℝ → ℝ}
    (hb : 0 ≤ b) (hx : T*p ≤ x) (hy : x ≤ y)
    (h₁ : g x ≤ b * exp (-8*x)) (h₂ : g y ≤ b * exp (-8*y)) :
    g x + g y ≤ 2*b * exp (-(8*T)*p) := by
  have ha := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -8*x ≤ -(8*T)*p by linarith)) hb
  have hc := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -8*y ≤ -(8*T)*p by linarith)) hb
  linarith

theorem finish {x y T D : ℝ} {g : ℝ → ℝ} (hg : Remainder g)
    (hT : 71/64 ≤ T) (hx : 0 < x) (hy : x ≤ y)
    (hD : D < 0.021) (hloss : entropy (x/T) ≤ 2*D) :
    g x + g y - D ≤ 4.4 * exp (-8*T) := by
  let a := min 1 (x/T)
  have ht : 0 < T := by linarith
  have hp : 0 < x/T := by positivity
  have he : entropy a ≤ 2*D := by
    have hh : 0 ≤ entropy (x/T) := sub_nonneg.mpr (log_le_sub_one_of_pos hp)
    unfold a
    rcases min_choice (1 : ℝ) (x/T) with h | h
    · rw [h]; simp only [entropy, log_one]; linarith
    · rw [h]; exact hloss
  have ha : 0.73 < a := small_diagonal (lt_min zero_lt_one hp) (by linarith)
  have hu : a ≤ 1 := min_le_left _ _
  have hx' : T*a ≤ x := by rw [mul_comm]; exact (le_div_iff₀ ht).mp (min_le_right _ _)
  have ht' : 8.875 ≤ 8*T := by linarith
  by_cases h : a ≤ 0.78
  · have hh : 0.61 ≤ x := by nlinarith
    have hh' := pair_upper (by norm_num : (0:ℝ) ≤ 4.1) hx' hy (hg.low x hh)
      (hg.low y (hh.trans hy))
    linarith only [hh', he, first_range ht' ha.le h, exp_pos (-8*T)]
  by_cases h' : a ≤ 0.92
  · have hh : 0.83 ≤ x := by nlinarith
    have hh' := pair_upper (by norm_num : (0:ℝ) ≤ 2.3) hx' hy (hg.middle x hh)
      (hg.middle y (hh.trans hy))
    linarith only [hh', he, second_range ht' (le_of_not_ge h) h', exp_pos (-8*T)]
  have hh : 1.02 ≤ x := by nlinarith
  have hh' := pair_upper (by norm_num : (0:ℝ) ≤ 2.08) hx' hy (hg.high x hh)
    (hg.high y (hh.trans hy))
  rw [neg_mul 8 T]
  linarith only [hh', he, third_range ht' (le_of_not_ge h') hu]

#print axioms finish
#print axioms first_range
#print axioms second_range
#print axioms third_range
end Quantitative.Angle
