import StrongThetaOnLine

noncomputable section
open Real MeasureTheory Filter Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Central

theorem absorbed_integral {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → ∀ A : ℝ, ∀ f : ℝ → ℂ,
      (∀ s, ‖f s‖ ≤ exp ((d/2:ℝ)*(A-b*s^2))) →
      ‖∫ s, f s‖ ≤ exp ((d/2:ℝ)*(A+η)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (const_absorb (∫ s : ℝ, exp (-b*s^2)) (show 0 < η/2 by positivity))
  refine ⟨n+2,?_⟩
  intro d hd A f h
  have hp : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have he (s : ℝ) : ‖f s‖ ≤ exp ((d/2:ℝ)*A)*exp (-b*s^2) := by
    refine (h s).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ b*s^2 by positivity)]
  have hi := (integrable_exp_neg_mul_sq hb).const_mul (exp ((d/2:ℝ)*A))
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall he)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hn d (by omega)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem Potential.off_int {P : ℂ → ℂ} (hP : Potential P) {p : Cell} {η : ℝ}
    (h : ∀ s : ℝ, ‖offLine P p s‖ ≤ exp ((p.dim/2:ℝ)*((P s).re+η))) :
    Integrable (offLine P p) := by
  obtain ⟨K,b,hb,hk⟩ := hP.growth
  have hd : (0:ℝ) < p.dim := by exact_mod_cast p.positive
  refine ((integrable_exp_neg_mul_sq (show 0 < (p.dim/2:ℝ)*b by positivity)).const_mul
    (exp ((p.dim/2:ℝ)*(K+η)))).mono' (off_cont hP p).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  refine (h s).trans ?_
  rw [← exp_add,exp_le_exp]
  have hu := hk _ (real_wall s)
  rw [Complex.ofReal_re] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hd.le]

theorem Potential.diagonal {P : ℂ → ℂ} (hP : Potential P) {A b η : ℝ}
    (hb : 0 < b) (he : ∀ s : ℝ, (P (Path.xy s (-2))).re ≤ A-b*s^2)
    (hη : 0 < η) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → 0 < d →
      ‖∫ s, family P d s‖ ≤ exp ((d/2:ℝ)*(A+η)) := by
  obtain ⟨n,hn⟩ := absorbed_integral hb hη
  refine ⟨n,?_⟩
  intro d hd h₀
  have hh := (hP.decay h₀ (le_refl (0:ℝ))).translate (t := -2) (by norm_num)
  simp_rw [weight_packet] at hh
  rw [hh]
  refine hn d hd A _ (fun s => ?_)
  rw [row,packet,Complex.ofReal_zero,mul_zero,sub_zero,Complex.norm_exp,Complex.re_ofReal_mul,
    Complex.add_re,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by linarith only [bottom_H s,he s]) (by positivity)

theorem Potential.split {P : ℂ → ℂ} (hP : Potential P) (p : Cell)
    (hi : Integrable (offLine P p)) :
    physical (family P) p = ((∫ s, offLine P p s) + ∫ s, family P p.dim s).re := by
  have hj := (hP.decay p.positive (le_refl (0:ℝ))).integrable (t := 0) (by norm_num)
  unfold row at hj
  simp only [Path.xy,Complex.ofReal_zero,zero_mul,add_zero,weight_packet] at hj
  rw [← integral_add hi hj,physical]
  simp only [offLine,mul_sub,mul_one,sub_add_cancel]

end Quantitative.Central
#print axioms Quantitative.Central.absorbed_integral
#print axioms Quantitative.Central.Potential.off_int
#print axioms Quantitative.Central.Potential.diagonal
#print axioms Quantitative.Central.Potential.split
