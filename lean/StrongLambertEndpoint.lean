import StrongLambertDecay

noncomputable section
open Real Set
namespace Quantitative.Lambert

structure Endpoint (T L c : ℝ) : Prop where
  start : 2 ≤ T
  safe : 8*T*small T < 1
  radius : T*(1-7.55*small T)/(4*(1-8*T*small T)) < L
  cost : 2*exp (bound T (small T)) ≤ c

theorem small_test {T d x : ℝ} (n : ℕ) (hd : 0 ≤ d) (hp : 0 ≤ x) (he : 2*T = n+d)
    (hx : 1 ≤ x*(2.7182818283^n*(∑ i ∈ Finset.range 6, d^i/i.factorial))) :
    small T ≤ x := by
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283)
    exp_one_gt_d9.le n
  have hb := sum_le_exp_of_nonneg hd 6
  have hh := mul_le_mul ha hb
    (Finset.sum_nonneg fun i _ => by positivity) (pow_nonneg (exp_pos _).le _)
  rw [← exp_natCast_mul,mul_one,← exp_add,← he] at hh
  rw [small,neg_mul,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact hx.trans (mul_le_mul_of_nonneg_left hh hp)

theorem endpoint_test {T L c x : ℝ} (ht : 2 ≤ T) (hx : small T ≤ x)
    (hu : 8*T*x < 1) (hl : T*(1-7.55*x)/(4*(1-8*T*x)) < L)
    (hc : 1 ≤ c/2)
    (hb : bound T x ≤ 2*((c/2-1)/(c/2+1)+((c/2-1)/(c/2+1))^3/3+
      ((c/2-1)/(c/2+1))^5/5)) : Endpoint T L c := by
  have hp : 0 < T := by linarith
  have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8*T by positivity)
  refine ⟨ht,hh.trans_lt hu,lt_of_le_of_lt ?_ hl,?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_nonneg (mul_nonneg hp.le (show 0 ≤ 8*T-7.55 by linarith))
      (sub_nonneg.mpr hx)]
  have he := (bound_le ht le_rfl hx hu).trans (hb.trans (Angle.log_lower_at hc))
  have hh' := exp_le_exp.mpr he
  rw [exp_log (by linarith : 0 < c/2)] at hh'
  linarith

end Quantitative.Lambert
#print axioms Quantitative.Lambert.endpoint_test
