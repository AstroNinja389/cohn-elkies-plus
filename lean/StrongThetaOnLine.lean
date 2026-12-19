import StrongWeightFamily
import StrongGlobalTheta

noncomputable section
open Real MeasureTheory Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Central

theorem on_line (s A : ℝ) :
    arcRate (curve s) ((H s).re + A) ≤ A := by
  have hp := curve_pos s
  have he := log_le_sub_one_of_pos (show 0 < 2*(curve s).re/π by positivity)
  rw [log_div (by positivity) pi_pos.ne',log_mul (by norm_num) hp.ne'] at he
  rw [arcRate,H_line,log_div pi_pos.ne' (by norm_num),excess]
  split
  · rw [rate,log_div (by positivity) pi_pos.ne',log_mul (by norm_num) hp.ne']
    linarith
  linarith

def offLine (P : ℂ → ℂ) (p : Cell) (s : ℝ) :=
  family P p.dim s*(p.gaussianSum (curve s)-1)

theorem line_bound {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty → ∀ P : ℂ → ℂ, ∀ s : ℝ,
      ‖offLine P p s‖ ≤ exp ((p.dim/2:ℝ)*((P s).re+η)) := by
  obtain ⟨n,hn⟩ := arc_theta hg hs hη
  refine ⟨n,?_⟩
  intro p hd hne P s
  rw [offLine,family,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.add_re]
  refine (hn p hd hne _ (curve_pos s) _).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (on_line _ _) le_rfl) (by positivity)

theorem off_cont {P : ℂ → ℂ} (hP : Potential P) (p : Cell) : Continuous (offLine P p) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have h₁ := (H_deriv (real_strip s)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have h₂ := (hP.diff _ (real_wall s)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hz : ContinuousAt curve s := by
    have hh := (Z_diff (real_strip s)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    simpa only [Function.comp_def,Z_line] using hh
  have hc := (p.gaussian_diff (curve_pos s)).continuousAt.comp hz
  exact ((continuousAt_const.mul (h₁.add h₂)).cexp).mul (hc.sub_const _)

theorem bottom_H (s : ℝ) : (fullH (Path.xy s (-2))).re ≤ 0 := by
  have hh : Path.xy s (-2) = dual (↑(-s:ℝ)) := by unfold Path.xy dual; push_cast; ring
  rw [hh,(full_dual (real_wall _)).2,(upper_eq (real_strip _)).1,(upper_eq (real_strip _)).2,
    Complex.sub_re,Complex.log_re,H_line,Z_line,sub_nonpos]
  exact log_le_log (curve_pos _) (Complex.re_le_norm _)

end Quantitative.Central
#print axioms Quantitative.Central.line_bound
#print axioms Quantitative.Central.off_cont
#print axioms Quantitative.Central.bottom_H
