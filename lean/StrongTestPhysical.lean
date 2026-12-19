import StrongLineEstimate

/-! The auxiliary family in §5 meets the physical-space part of
WindowEstimates uniformly over all cubic cells. -/
noncomputable section
open Real MeasureTheory Filter Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Central

theorem physical_empty {p : Cell} (hp : ¬p.sites.Nonempty) (w : Weight) :
    physical w p = 0 := by
  simp [physical,Cell.gaussianSum,Finset.not_nonempty_iff_eq_empty.mp hp]

theorem Potential.physical_bound {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {P : ℂ → ℂ} (hP : Potential P) {b η : ℝ} (hb : 0 < b)
    (ht : ∀ s : ℝ, (P s).re ≤ -b*s^2)
    (hl : ∀ s : ℝ, (P (Path.xy s (-2))).re ≤ -b*s^2)
    (hη : 0 < η) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → physical (family P) p ≤ exp ((p.dim/2:ℝ)*η) := by
  have he : 0 < η/3 := by positivity
  obtain ⟨n₁,h₁⟩ := line_bound hg hs he
  obtain ⟨n₂,h₂⟩ := absorbed_integral hb he
  obtain ⟨n₃,h₃⟩ := hP.diagonal (A := 0) hb (fun s => by simpa [neg_mul] using hl s) he
  obtain ⟨n₄,h₄⟩ := eventually_atTop.1 (const_absorb 2 (show 0 < η/6 by positivity))
  refine ⟨n₁+n₂+n₃+n₄,?_⟩
  intro p hd
  by_cases hn : p.sites.Nonempty
  · have hh := h₁ p (by omega) hn P
    have hu := h₂ p.dim (by omega) (η/3) (offLine P p) (fun s =>
      (hh s).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith only [ht s]) (by positivity))))
    have hv := h₃ p.dim (by omega) p.positive
    rw [hP.split p (hP.off_int hh)]
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have hv' := hv.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show 0+η/3 ≤ η/3+η/3 by linarith) (by positivity)))
    refine (add_le_add hu hv').trans ?_
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right (h₄ p.dim (by omega)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [physical_empty hn]
  exact (exp_pos _).le

def test (δ : ℝ) (w : ℂ) := -(δ:ℂ)*w^2-2*Complex.I*δ*w

theorem test_re (δ : ℝ) (w : ℂ) :
    (test δ w).re = -δ*w.re^2+δ*w.im*(w.im+2) := by
  simp [test,sq,Complex.mul_re,Complex.mul_im]
  ring

theorem self_dual (δ : ℝ) : test δ ∘ dual = test δ := by
  funext w
  simp only [Function.comp_apply,test,dual]
  ring

theorem test_potential {δ : ℝ} (hδ : 0 < δ) : Potential (test δ) where
  diff _ _ := by unfold test; fun_prop
  growth := by
    refine ⟨0,δ,hδ,?_⟩
    intro w hw
    rw [test_re]
    have he := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hδ.le hw.2) (show 0 ≤ w.im+2 by linarith [hw.1])
    linarith only [he]

theorem test_physical {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → physical (family (test δ)) p ≤ exp ((p.dim/2:ℝ)*η) := by
  refine (test_potential hδ).physical_bound hg hs hδ ?_ ?_ hη
  · intro s; simp [test_re]
  intro s
  rw [test_re,Path.xy_re,Path.xy_im]
  ring_nf
  exact le_rfl

end Quantitative.Central
#print axioms Quantitative.Central.Potential.physical_bound
#print axioms Quantitative.Central.self_dual
#print axioms Quantitative.Central.test_physical
