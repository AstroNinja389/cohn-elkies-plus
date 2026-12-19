import StrongThetaEdges
import StrongShiftIntegral

/-! The contribution of the positive panel of the deformed integral.
In contrast to the two scalar functions H and Z, the theta series
may vary with the dimension and the packing. -/
noncomputable section
open Real Set Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Rectangle

structure Perturbation (U P : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ P panel
  left : ∀ w ∈ panel, w.re = 4.3 → 1e6*(U w).re ≤ 255*(-w.im)+1e-40
  right : ∀ w ∈ panel, w.re = 5.3 → 1e6*(U w).re ≤ 74*(-w.im)+1e-40
  base : ∀ w ∈ panel, w.im = -1/2 → 1e6*(U w).re ≤ 62
  far : ∀ w ∈ panel, w.im = -1/2 → 5.2 ≤ w.re → 1e6*(U w).re ≤ 32
  gap : ∀ w ∈ detour, (P w).re - (U w).re ≤ -4.42e-11

variable {U P H Z : ℂ → ℂ} {p : Cell}

theorem Perturbation.bound (h : Perturbation U P)
    (ht : EdgeBounds (wave p H Z) (unit p) 1e-8) (w : ℂ) (hw : w ∈ detour) :
    ‖wave p (H+P) Z w‖ ≤ exp ((p.dim/2:ℝ)*(-4.4e-11)) := by
  have hn : 0 ≤ unit p := by unfold unit; positivity
  have hb : w ∈ box := panel_sub hw.1
  have hv : 0 ≤ -w.im := neg_nonneg.mpr hw.1.2.2
  have he : exp (unit p*(1e6*(U w).re))*‖wave p H Z w‖ ≤ exp (unit p*2e-8) := by
    rcases hw.2 with hl | hr | hd
    · exact (ht.vertical hn hb (.inl ⟨hl,h.left w hw.1 hl⟩)).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hv]) hn))
    · exact (ht.vertical hn hb (.inr ⟨hr,h.right w hw.1 hr⟩)).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hv]) hn))
    · exact (ht.horizontal hn hb hd hw.1.1.2 (h.base w hw.1 hd) (h.far w hw.1 hd)).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) hn))
  have hs := mul_le_mul_of_nonneg_left he
    (exp_pos ((p.dim/2:ℝ)*((P w).re-(U w).re))).le
  rw [wave_abs,← mul_assoc,← mul_assoc,← exp_add,← exp_add,← exp_add] at hs
  rw [wave_abs,Pi.add_apply,Complex.add_re]
  unfold unit at hs
  refine le_trans (le_of_eq ?_) (hs.trans (exp_le_exp.mpr ?_))
  · congr 2
    ring
  · have hh := mul_le_mul_of_nonneg_left (h.gap w hw) (Nat.cast_nonneg (α := ℝ) p.dim)
    linarith only [hh,Nat.cast_nonneg (α := ℝ) p.dim]

theorem Curve.panel_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (h : Curve H Z) (hu : Perturbation U P) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty →
    ‖∫ x : ℝ in 4.3..5.3, wave p (H+P) Z x‖ ≤ exp ((p.dim/2:ℝ)*(-4.39e-11)) := by
  obtain ⟨n₁,h₁⟩ := h.edges hk hg hs (show (0:ℝ) < 1e-8 by norm_num)
  obtain ⟨n₂,h₂⟩ := Filter.eventually_atTop.1
    (const_absorb 2 (show (0:ℝ) < 5e-14 by norm_num))
  refine ⟨n₁+n₂,?_⟩
  intro p hd hne
  have hdif : DifferentiableOn ℂ (wave p (H+P) Z) panel := by
    intro w hw
    have hb := panel_sub hw
    have hf := (h.dH w hb).differentiableWithinAt.add (hu.diff w hw)
    exact ((hf.const_mul _).cexp).mul
      (((p.gaussian_diff (h.pos w hb)).comp w (h.dZ w hb)).sub_const 1).differentiableWithinAt
  refine (shift_bound hdif (hu.bound (h₁ p (by omega) hne))).trans ?_
  refine (mul_le_mul_of_nonneg_right (h₂ p.dim (by omega)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.Perturbation.bound
#print axioms Quantitative.Rectangle.Curve.panel_bound
