import StrongLambertTransform
import StrongLambertKernel

noncomputable section
open Real Quantitative.Angle
namespace Quantitative.Lambert

theorem F_eq {P : ℝ} (hp : 0 < P) : F (step P) =
    (1+log (P/(2*π)))/2 + 4*P*(V (small P)-V (small P^2)) + 2*U (small P)-U (small P^2) := by
  obtain ⟨_,h₂,h₄⟩ := dual_step hp
  have ht := step_pos hp
  rw [F,v_modular (2*step P) (by positivity),v_modular (4*step P) (by positivity),
    u_modular (2*step P) (by positivity),u_modular (4*step P) (by positivity),
    h₂,h₄,small_two]
  unfold v u step small
  rw [neg_mul]
  simp (disch := positivity) only [log_div,log_mul,
    log_pow,Nat.cast_ofNat,show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num]
  field_simp
  ring

theorem radius_eq {P : ℝ} (hp : 0 < P) : A (step P)/(2*B (step P)) = X P := by
  rw [A_eq hp,B_eq hp,X,radius]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  ring

theorem entropy_eq {P : ℝ} (hp : 2 ≤ P) : F (step P) = L (X P)+G P := by
  have hn : 0 < numerator P := by linarith [numerator_pos hp]
  have hd := (denominator_bounds hp).1
  have he : 0 < P := by linarith
  rw [F_eq he,L,X,radius,G,excess]
  simp (disch := positivity) only [log_div,log_mul,
    log_exp,show log 4 = 2*log 2 by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num]
  ring

end Quantitative.Lambert
#print axioms Quantitative.Lambert.radius_eq
#print axioms Quantitative.Lambert.entropy_eq
