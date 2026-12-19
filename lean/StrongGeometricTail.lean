import StrongProfileFormula

/-! A fixed part of the exponent pays for every geometric window
and the Gaussian integral. The remainder is used at the sharp rate. -/
noncomputable section
open Real MeasureTheory Filter Quantitative.Central
namespace Quantitative.Tail

def farCost (b : ℝ) := 2+log (π/b)+b

theorem interpolate {L M b A K τ q T s X : ℝ} {i : ℕ}
    (hM : 0 < M) (hL : M+1 ≤ L) (hb : 0 < b) (hτ : 0 < τ) (hq : 1 < q)
    (hpay : M*(2*log q) = log 2) (ht : τ*(q^i)^2 ≤ T)
    (h₁ : X ≤ A-b*s^2) (h₂ : X ≤ K-log T) :
    L*X ≤ L*A + M*(K-A-log τ) - i*log 2 - b*s^2 := by
  have hp := zero_lt_one.trans hq
  have hh := log_le_log (by positivity) ht
  rw [log_mul hτ.ne' (by positivity),log_pow,log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have he := mul_le_mul_of_nonneg_left (h₂.trans (sub_le_sub_left hh _)) hM.le
  have hu := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L-M by linarith)
  have hl := mul_le_mul_of_nonneg_right hL (show 0 ≤ b*s^2 by positivity)
  linarith only [he,hu,hl,congrArg (fun x : ℝ => i*x) hpay]

structure Rates (P : ℂ → ℂ) (τ A b K : ℝ) : Prop where
  start : 0 < τ
  gauss : 0 < b
  near : ∀ T, τ ≤ T → ∀ s, cost P T s ≤ A-b*s^2
  far : ∀ T, τ ≤ T → ∀ s, cost P T s ≤ K-log T

variable {P : ℂ → ℂ} {τ A b K q η : ℝ}

theorem Rates.profile_bound (h : Rates P τ A b K) (hP : Potential P)
    (hq : 1 < q) (hη : 0 < η) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → 0 < d → ∀ (i : ℕ) (r : ℝ), 0 < r →
    τ*(q^i)^2 ≤ shape d r →
    |profile (family P) d r| ≤ normalizer d * exp ((d/2:ℝ)*(A+η)) * (1/2)^i := by
  let M := log 2 / (2*log q)
  have hq' := log_pos hq
  have hm : 0 < M := div_pos (log_pos (by norm_num)) (by positivity)
  have hh : M*(2*log q) = log 2 := div_mul_cancel₀ _ (by positivity)
  let B := M*(K-A-log τ)
  let g (s : ℝ) := exp (-b*s^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq h.gauss
  obtain ⟨n₁,hn⟩ := exists_nat_gt (2*(M+1))
  obtain ⟨n₂,h₂⟩ := eventually_atTop.1
    (FourPoint.const_absorb (exp B * ∫ s, g s) (show 0 < η/2 by positivity))
  refine ⟨n₁+n₂,?_⟩
  intro d hd hd' i r hr ht
  let L : ℝ := d/2
  have hl : M+1 ≤ L := by
    have hu : (n₁:ℝ) ≤ d := by exact_mod_cast (show n₁ ≤ d by omega)
    unfold L
    linarith
  have hs : τ ≤ shape d r :=
    (le_mul_of_one_le_right h.start.le (one_le_pow₀ (one_le_pow₀ hq.le))).trans ht
  let C := normalizer d*exp (L*A)*exp B*(1/2)^i
  have hb (s : ℝ) : ‖weighted P d r s‖ ≤ C*g s := by
    have hc := interpolate hm hl h.gauss h.start hq hh ht (h.near _ hs s) (h.far _ hs s)
    have he : (1/2:ℝ)^i = exp (-(i:ℝ)*log 2) := by
      rw [neg_mul,exp_neg,Real.exp_natCast_mul,exp_log (by norm_num),one_div,inv_pow]
    rw [weighted_norm P hd' hr]
    unfold C g
    rw [he,mul_assoc (normalizer d),mul_assoc (normalizer d),mul_assoc (normalizer d),
      ← exp_add,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply exp_le_exp.mpr
    change L*_ ≤ _
    unfold B
    linarith only [hc]
  rw [profile_identity hP hd']
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_of_norm_le
    (hg.const_mul C) (Eventually.of_forall hb)).trans ?_)
  rw [integral_const_mul]
  have hc := mul_le_mul_of_nonneg_left (h₂ d (by omega))
    (show 0 ≤ normalizer d * exp (L*A) * (1/2:ℝ)^i by unfold normalizer; positivity)
  refine le_trans (le_of_eq ?_) (hc.trans_eq ?_)
  · unfold C
    ring
  rw [mul_right_comm _ ((1/2:ℝ)^i),mul_assoc (normalizer d),← exp_add]
  unfold L
  ring_nf

end Quantitative.Tail
#print axioms Quantitative.Tail.interpolate
#print axioms Quantitative.Tail.Rates.profile_bound
