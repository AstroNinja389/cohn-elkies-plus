import StrongCentralIntegral
import StrongLineSymmetry
import StrongSplitIntervals
import StrongTestPhysical
import StrongPanel

/-! No asymptotic integral estimate appears among the assumptions:
one scalar contour condition in the center, one on the rectangle,
and pointwise decay on the rest of the real line and the lower boundary. -/
noncomputable section
open Real MeasureTheory Filter Quantitative.FourPoint Quantitative.Angle
open scoped ComplexConjugate
namespace Quantitative.Central

structure PhysicalData (P : ℂ → ℂ) (a c : ℝ) : Prop where
  potential : Potential P
  symm : ∀ s : ℝ, P (↑(-s:ℝ)) = conj (P s)
  size : 0 ≤ a
  small : a < 4.3
  pos : 0 < c
  bottom : ∀ s : ℝ, (P (Path.xy s (-2))).re ≤ -9e-10-c*s^2
  outer : ∀ s : ℝ, a ≤ |s| → (|s| ≤ 4.3 ∨ 5.3 ≤ |s|) → (P s).re ≤ -4.4e-11-c*s^2
  center : crossing P (-a) a (-4.32e-11)
  patch : ∃ U, Rectangle.Perturbation U P

theorem five_terms {u v w y z : ℂ} {B : ℝ}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
    (u+v+w+y+z).re ≤ 5*B := by
  simp only [Complex.add_re]
  linarith only [(Complex.re_le_norm _).trans hu,(Complex.re_le_norm _).trans hv,
    (Complex.re_le_norm _).trans hw,(Complex.re_le_norm _).trans hy,(Complex.re_le_norm _).trans hz]

theorem PhysicalData.main_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z) {P : ℂ → ℂ} {a c : ℝ}
    (h : PhysicalData P a c) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim →
      physical (family P) p ≤ exp (-4.31e-11*(p.dim/2:ℝ)) := by
  obtain ⟨U,hu⟩ := h.patch
  obtain ⟨n₁,h₁⟩ := h.center.integral hg hs (show (-4.32e-11:ℝ) < -4.315e-11 by norm_num)
  obtain ⟨n₂,h₂⟩ := hc.panel_bound hk hg hs hu
  obtain ⟨n₃,h₃⟩ := h.potential.diagonal h.pos h.bottom (show (0:ℝ) < 1e-10 by norm_num)
  obtain ⟨n₄,h₄⟩ := line_bound hg hs (show (0:ℝ) < 1e-13 by norm_num)
  obtain ⟨n₅,h₅⟩ := absorbed_integral h.pos (show (0:ℝ) < 1e-13 by norm_num)
  obtain ⟨n₆,h₆⟩ := eventually_atTop.1 (const_absorb 5 (show (0:ℝ) < 2.5e-14 by norm_num))
  refine ⟨n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  intro p hd
  by_cases hn : p.sites.Nonempty
  · have hl := h₄ p (by omega) hn P
    have hi := h.potential.off_int hl
    have hm := h₅ p.dim (by omega) (-4.39e-11) (rest a (offLine P p)) (fun s =>
      rest_estimate h.size h.small (exp_pos _).le (fun ha ho =>
        (hl s).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith only [h.outer s ha ho]) (by positivity)))))
    have hp := h₂ p (by omega) hn
    simp_rw [real_wave] at hp
    have hr := interval_reflect (off_reflect h.symm p) (by norm_num : (4.3:ℝ) ≤ 5.3)
    have he (A : ℝ) (ha : A ≤ -4.315e-11) :
        exp ((p.dim/2:ℝ)*A) ≤ exp ((p.dim/2:ℝ)*(-4.315e-11)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (by positivity))
    rw [h.potential.split p hi,split_three hi h.size]
    refine (five_terms (hm.trans (he _ (by norm_num))) (h₁ p (by omega) hn)
      (hp.trans (he _ (by norm_num))) (hr.le.trans (hp.trans (he _ (by norm_num))))
      ((h₃ p.dim (by omega) p.positive).trans (he _ (by norm_num)))).trans ?_
    refine (mul_le_mul_of_nonneg_right (h₆ p.dim (by omega)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [physical_empty hn]
  exact (exp_pos _).le

end Quantitative.Central
#print axioms Quantitative.Central.PhysicalData.main_bound
