import StrongWeightFamily

/-! The radial coefficient after Fourier transformation is exactly
the integral with the reflected potential, in every positive dimension.
This includes the contour shift and the square-root branch in odd dimension. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative.Central

theorem reflected_integrand (P : ℂ → ℂ) (d : ℕ) (x s : ℝ) :
    radialIntegrand (family P) d 1 x s = packet (P ∘ dual) d x (dual s) := by
  obtain ⟨hz,hh⟩ := full_dual (real_wall s)
  obtain ⟨hz',hh'⟩ := upper_eq (real_strip s)
  have hn : curve s ≠ 0 := Z_line s ▸ Z_ne (real_strip s)
  unfold radialIntegrand
  simp only [Complex.ofReal_one,one_pow,one_mul,packet,hz,hh,hz',hh',Z_line,Function.comp_apply,
    dual_dual,family]
  rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hn),log_invert (curve_pos s),
    ← Complex.exp_natCast_mul,← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem Potential.fourier {P : ℂ → ℂ} (hP : Potential P) {d : ℕ} (hd : 0 < d)
    {x : ℝ} (hx : 0 ≤ x) :
    radial (family P) d 1 x = (∫ s : ℝ, packet (P ∘ dual) d x s).re := by
  let f := packet (P ∘ dual) d x
  have hh (s : ℝ) : radialIntegrand (family P) d 1 x s = row f (-2) (-s) := by
    rw [reflected_integrand]
    have he : dual s = Path.xy (-s) (-2) := by unfold dual Path.xy; push_cast; ring
    rw [he]
    rfl
  change (∫ s, radialIntegrand (family P) d 1 x s).re = (∫ s : ℝ, f s).re
  have he : Decays f := hP.reflect.decay hd hx
  rw [he.translate (t := -2) (by norm_num)]
  simp_rw [hh]
  rw [integral_neg_eq_self]

theorem Potential.radial_line {P : ℂ → ℂ} (hP : Potential P) {d : ℕ} (hd : 0 < d)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ} (ht : t ∈ Set.Icc (-2:ℝ) 0) :
    radial (family P) d 1 x = (∫ s, row (packet (P ∘ dual) d x) t s).re := by
  rw [hP.fourier hd hx,(hP.reflect.decay hd hx).translate ht]

end Quantitative.Central
#print axioms Quantitative.Central.reflected_integrand
#print axioms Quantitative.Central.Potential.fourier
#print axioms Quantitative.Central.Potential.radial_line
