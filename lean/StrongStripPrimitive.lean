import StrongOpenStrip
import StrongCentralTaylor

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

def H (w : ℂ) := (↑(log (π/2)):ℂ) + Path.primitive (fun z => r z*deriv Z z) w

@[simp] theorem H_zero : H 0 = ↑(log (π/2)) := by simp [H]

theorem H_deriv {w : ℂ} (hw : w ∈ strip) :
    HasDerivAt H (r w * deriv Z w) w := by
  have hz : DifferentiableOn ℂ Z strip := fun _ h => (Z_diff h).differentiableWithinAt
  have hr : DifferentiableOn ℂ r strip := fun _ h => (r_diff h).differentiableWithinAt
  have hd := hr.mul (hz.deriv strip_domain.isOpen)
  exact (strip_domain.derivative hd hw).const_add _

theorem H_primitive : Primitive H where
  origin := by simp
  diff w hw := H_deriv (show |w.im| < 2 from
    ((Complex.abs_im_le_norm w).trans hw).trans_lt (by norm_num))

theorem rZ {w : ℂ} (hw : w ∈ strip) : r w * Z w = 1-I*w/2 := by
  rw [r,Z,B,mul_mul_mul_comm,mul_inv_cancel₀ (F_nonzero (kw_im hw)),mul_one]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  unfold k
  push_cast
  field_simp
  ring

@[simp] theorem real_strip (s : ℝ) : (s:ℂ) ∈ strip := by norm_num [strip]

theorem r_line (s : ℝ) : r s = ((↑((curve s).re):ℂ))⁻¹ := by
  have he : Z s = (↑((curve s).re):ℂ)*(1-I*s/2) := by
    rw [Z_line]
    by_cases hn : s = 0
    · simp [hn,curve,Complex.div_ofNat_re]
    rw [curve,ite_eq_right hn]
    simp only [Complex.sub_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero]
    have hn' : (s:ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  have hu : 1-I*(s:ℂ)/2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.div_ofNat_re] at this
  have hh := rZ (real_strip s)
  rw [he,← mul_assoc] at hh
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hu (hh.trans (one_mul _).symm))

theorem H_line (s : ℝ) : (H s).re = log (curve s).re := by
  let f (t : ℝ) := (H t).re - log (Z t).re
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hh := (H_deriv (real_strip t)).real_of_complex
    have ht := (Z_diff (real_strip t)).hasDerivAt.real_of_complex
    have hp : (Z t).re ≠ 0 := by rw [Z_line]; exact (curve_pos t).ne'
    have hw := hh.sub (ht.log hp)
    rw [r_line,← Complex.ofReal_inv,Complex.re_ofReal_mul,inv_mul_eq_div,Z_line,sub_self] at hw
    exact hw
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  have h₀ : (Z 0).re = π/2 := by
    simpa [curve,Complex.div_ofNat_re] using congrArg Complex.re (Z_line 0)
  unfold f at he
  rw [Z_line s,Complex.ofReal_zero,h₀,H_zero,Complex.ofReal_re,sub_self] at he
  exact sub_eq_zero.mp he

end Quantitative.Central
#print axioms Quantitative.Central.H_primitive
#print axioms Quantitative.Central.rZ
#print axioms Quantitative.Central.H_line
