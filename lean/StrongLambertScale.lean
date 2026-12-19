import StrongLambertLog

noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem first_log {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.0184)
    (ha : 1-8*x+23*x^2 ≤ a) : -log a/2 ≤ 4*x+6*x^2 := by
  let z := 8*x-23*x^2
  have hz : 0 ≤ z := by unfold z; nlinarith
  have hd : 0 < 1-z := by unfold z; nlinarith
  have he : z^2/(2*(1-z)) ≤ 35*x^2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold z
    linarith only [mul_nonneg (show 0 ≤ 6-192*x+1081*x^2 by nlinarith) (sq_nonneg x)]
  have hh := log_left hz (by linarith)
  have hl := log_le_log hd (show 1-z ≤ a by unfold z; linarith)
  unfold z at hh he hl
  linarith only [hh,he,hl]

theorem second_log {P x b : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x) (hu : x ≤ 0.0184)
    (hb : 0 < b) (hb' : b ≤ 1-8*P*(x-2.1*x^2)) :
    log b/2 ≤ -4*P*(x-2.1*x^2)-14.5*P^2*x^2 := by
  let z := 8*P*(x-2.1*x^2)
  have hz : 0 ≤ z := mul_nonneg (by positivity) (by nlinarith)
  have hl : 7.68*P*x ≤ z := by
    unfold z
    linarith only [mul_nonneg hP (mul_nonneg (show 0 ≤ 0.32-16.8*x by linarith) hx)]
  have hh := log_right hz (show z < 1 by unfold z; linarith)
  have he := log_le_log hb hb'
  have ht := pow_le_pow_left₀ (by positivity) hl 2
  unfold z at hh ht
  linarith only [hh,ht,he,mul_nonneg (sq_nonneg P) (sq_nonneg x)]

def excess (P a b V U : ℝ) := 4*P*V+U-log a/2+log b/2

theorem excess_le {P x a b V U : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x) (hu : x ≤ 0.0184)
    (ha : 1-8*x+23*x^2 ≤ a) (hb : 0 < b) (hb' : b ≤ 1-8*P*(x-2.1*x^2))
    (hv : V ≤ x+2.1*x^2) (hw : U ≤ -2*x-2*x^2) :
    excess P a b V U ≤ 2*x+(4+18*P-14.5*P^2)*x^2 := by
  unfold excess
  linarith only [first_log hx hu ha,second_log hP hx hu hb hb',hw,
    mul_le_mul_of_nonneg_left hv hP,mul_nonneg hP (sq_nonneg x)]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.excess_le
