import StrongBoxCoordinates

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

theorem affine_bound {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    y*u y+s*v y ≤ 2*S s := by
  obtain ⟨hu,huv,hv⟩ := trig hy
  linarith only [mul_le_of_le_one_right hy.1 (huv.trans hv),
    mul_le_of_le_one_right (span_pos hs).le hv,hs.2,hy.2,(S_lower hs).1]

theorem compare_algebra {a b x z s y : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hz : x ≤ z) (hy : 0 ≤ y) (hh : y*x+s*z ≤ 2*a) :
    (x*z-y/2*b*x-s/2*a*z)/(a^2+x^2) ≤ 2*x*z/a^2-(y*x+s*z)/(2*a) := by
  have hp : 0 ≤ z := hx.trans hz
  have ht : (y*x+s*z)*x^2/(2*a) ≤ x*z := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (2*a)*x^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ ≤ _ := by rw [pow_two,mul_comm (x*z)]; gcongr
  rw [div_le_iff₀ (by positivity : 0 < a^2+x^2)]
  have he : (2*x*z/a^2-(y*x+s*z)/(2*a))*(a^2+x^2) =
      2*x*z-y/2*a*x-s/2*a*z + 2*x*z*x^2/a^2 - (y*x+s*z)*x^2/(2*a) := by
    field_simp
    ring
  rw [he]
  have hl : y/2*a*x ≤ y/2*b*x := by gcongr
  linarith only [hl,ht,show 0 ≤ 2*x*z*x^2/a^2 by positivity]

def ceiling (s y : ℝ) :=
  u y^2/S s^2-((s+1/K)*u y-y*v y)/(2*S s)

def speed (s y : ℝ) :=
  K*(2*u y*v y/S s^2-(y*u y+s*v y)/(2*S s))

theorem du (y : ℝ) : HasDerivAt u (v y*K) y := by
  unfold u v
  simpa using ((hasDerivAt_id' y).const_mul K).sin

theorem dv (y : ℝ) : HasDerivAt v (-u y*K) y := by
  unfold u v
  simpa using ((hasDerivAt_id' y).const_mul K).cos

theorem ceiling_deriv (s y : ℝ) : HasDerivAt (ceiling s) (speed s y) y := by
  have hh := (((du y).fun_pow 2).div_const (S s^2)).fun_sub
    ((((du y).const_mul (s+1/K)).fun_sub ((hasDerivAt_id' y).fun_mul (dv y))).div_const (2*S s))
  convert hh using 1 <;> try rfl
  unfold speed
  have hk := K_pos
  have h : 1/K*K = 1 := one_div_mul_cancel hk.ne'
  field_simp
  ring

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.compare_algebra
#print axioms Quantitative.Rectangle.ceiling_deriv
