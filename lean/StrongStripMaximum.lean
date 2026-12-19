import StrongRectangle
import StrongFarBound

noncomputable section
open Real Set Quantitative.Central
open scoped Complex
open Complex (I)
namespace Quantitative.Saddle

def panel (L : ℝ) := Icc (-L) L ×ℂ Icc (-2) 0

theorem panel_closed (L : ℝ) : closure (panel L) = panel L := by
  rw [panel,Complex.closure_reProdIm,closure_Icc,closure_Icc]

theorem panel_edges {L : ℝ} {w : ℂ} (hw : w ∈ frontier (panel L)) :
    w.im = -2 ∨ w.im = 0 ∨ |w.re| = L := by
  have hh : w ∈ panel L := panel_closed L ▸ frontier_subset_closure hw
  have hn : w ∉ interior (panel L) := hw.2
  rw [panel,Complex.interior_reProdIm,interior_Icc,interior_Icc,Complex.mem_reProdIm] at hn
  by_contra! h
  exact hn ⟨abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hh.1) h.2.2),
    ⟨lt_of_le_of_ne hh.2.1 h.1.symm,lt_of_le_of_ne hh.2.2 h.2.1⟩⟩

theorem panel_max {L ε : ℝ} (hl : 4 ≤ L) (he : 12/L^2 ≤ ε)
    (ht : ∀ w : ℂ, w.im = 0 → (deriv fullZ w).im ≤ 0)
    (hb : ∀ w : ℂ, w.im = -2 → (deriv fullZ w).im ≤ 0)
    {z : ℂ} (hz : z ∈ panel L) : (deriv fullZ z).im ≤ ε := by
  let f (w : ℂ) := Complex.exp (-I*deriv fullZ w)
  have heq (w : ℂ) : ‖f w‖ ≤ exp ε ↔ (deriv fullZ w).im ≤ ε := by
    unfold f
    rw [Complex.norm_exp,neg_mul,Complex.neg_re,
      Complex.I_mul_re,neg_neg,Real.exp_le_exp]
  have hd : DifferentiableOn ℂ f (closure (panel L)) := by
    rw [panel_closed]
    intro w hw
    exact ((differentiableAt_const _).mul
      (full_analytic (show w ∈ wall from hw.2)).1.deriv.differentiableAt).cexp.differentiableWithinAt
  have hu : Bornology.IsBounded (panel L) := isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded
  apply (heq z).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hu hd.diffContOnCl
    (fun w hw => (heq w).mpr ?_) (subset_closure hz)
  have hh : w ∈ panel L := panel_closed L ▸ frontier_subset_closure hw
  have hp : 0 ≤ ε := le_trans (by positivity) he
  by_cases hx : w.im = -2
  · exact (hb w hx).trans hp
  rcases panel_edges hw with h | h | h
  · contradiction
  · exact (ht w h).trans hp
  have hs : w ∈ strip := by
    change |w.im| < 2
    exact abs_lt.mpr ⟨lt_of_le_of_ne hh.2.1 (Ne.symm hx),by linarith [hh.2.2]⟩
  refine (Complex.im_le_norm _).trans ((Z_far_bound hs (hl.trans_eq h.symm)).trans ?_)
  rwa [h]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.panel_max
