import StrongLogBounds

/-! A single linear estimate on [1/2, 0.62] for the
Kabatiansky–Levenshtein exponent. Parameter t satisfies
x = 1/2 + t/(1-t)^2 and u = t^2/(1-t^2). -/
noncomputable section
open Real
namespace Quantitative.Angle

def KL (u : ℝ) := (1+u)*log (1+u) - u*log u

theorem log_tangent {t : ℝ} (ht : 0 < t) :
    t*(1-2*log t) ≤ 2/10.24 + 3.654*t := by
  have hh := log_minor ht (show (0:ℝ) < 1/10.24 by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one] at hh
  have hi := mul_le_mul_of_nonneg_right hh ht.le
  rw [sub_mul,div_mul_cancel₀ _ ht.ne'] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right log1024 ht.le]

theorem KL_upper {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    KL (t^2/(1-t^2)) ≤ (t^2/(1-t^2))*(1-2*log t) := by
  have hp : 0 < 1-t^2 := by nlinarith
  let u := t^2/(1-t^2)
  have hu : 0 < u := by unfold u; positivity
  have he : u = (1+u)*t^2 := by unfold u; field_simp; ring
  have hl : KL u ≤ u*(1-2*log t) := by
    have hh : log u = log (1+u) + 2*log t := by
      conv => lhs; rw [he,log_mul (by positivity) (by positivity),log_pow]
      push_cast
      rfl
    unfold KL
    rw [hh]
    linarith only [log_le_sub_one_of_pos (show 0 < 1+u by positivity)]
  exact hl

theorem KL_line {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : t/(1-t)^2 ≤ 0.12) :
    KL (t^2/(1-t^2)) ≤ 0.4545*(t/(1-t)^2) := by
  have hm := sub_pos.mpr ht'
  have ht₀ : t ≤ 0.09771 := by
    rw [div_le_iff₀ (by positivity)] at hx
    by_contra! h
    nlinarith
  have hs : (1-t)*(t*(1-2*log t)) ≤ 0.4545*(1+t) := by
    refine (mul_le_mul_of_nonneg_left (log_tangent ht) hm.le).trans ?_
    nlinarith only [ht₀,sq_nonneg (t-0.09771)]
  refine (KL_upper ht ht').trans ?_
  rw [show 1-t^2 = (1-t)*(1+t) by ring]
  have h₀ : 0 < 1+t := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs ht.le,hs]

theorem KL_mid {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : 0.12 ≤ t/(1-t)^2) (hx' : t/(1-t)^2 ≤ 0.25) :
    KL (t^2/(1-t^2)) ≤ 0.05517+0.72*(t/(1-t)^2-0.12) := by
  have hm := sub_pos.mpr ht'
  have hp : 0 < 1-t^2 := by nlinarith
  rw [le_div_iff₀ (by positivity)] at hx
  rw [div_le_iff₀ (by positivity)] at hx'
  have h₀ : 0.097 ≤ t := by by_contra! hh; nlinarith
  have h₁ : t ≤ 0.172 := by by_contra! hh; nlinarith
  have hs := mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)
  have hc := mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg (0.172-t))
  refine (KL_upper ht ht').trans ?_
  calc
    _ = t/(1-t^2)*(t*(1-2*log t)) := by ring
    _ ≤ t/(1-t^2)*(2/10.24 + 3.654*t) :=
      mul_le_mul_of_nonneg_left (log_tangent ht) (by positivity)
    _ ≤ _ := by
      rw [show 1-t^2 = (1-t)*(1+t) by ring]
      have h₂ : 0 < 1+t := by positivity
      have hh : (1-t)*(t*(2/10.24+3.654*t)) ≤
          0.05517*((1-t)^2*(1+t))+0.72*((t-0.12*(1-t)^2)*(1+t)) := by
        linarith only [hs,hc,h₀,h₁]
      field_simp
      linarith only [hh]

end Quantitative.Angle
#print axioms Quantitative.Angle.KL_mid
#print axioms Quantitative.Angle.KL_line
