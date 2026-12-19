import StrongJetTerms

noncomputable section
open Real Quantitative.Central Quantitative.Rectangle Quantitative.FourPoint
namespace Quantitative.Model
open Jet

theorem verify_ok {p : Jet} {s z : ℝ} (hs : s ∈ span) (hz : |z| ≤ 1) (hp : p.Tracks z s)
    (h : verify p = true) :
    checks s (Z (point s (1/2))).re (tau (point s (1/2)) (Z (point s (1/2)))) := by
  have ha := a_ok hp hz hs
  have ht := tau_ok hp hz hs
  have hr := ratio_ok hp hz
  have hf := (omega_ok hp hz).div ha hz
  have hw := width_ok ha hr hz
  have hq := q_ok (alpha_ok ha hr hz) ht hz
  have hb := (j1 z).sub (part_ok hp hz)
  have hc := (j1 z).add (hf.sq hz)
  have hA := (j2495 z).sub ((j500 z).mul hp hz)
  have hB := (j607 z).sub ((j104 z).mul hp hz)
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  exact ⟨ha.le (jr75 z) hz h₁, ht.positive hz h₂,(jr75 z).le hw hz h₃,
    (jr16 z).le hq hz h₄,hf.le (jr14 z) hz h₅,
    test_ok hp ha hr hb (hq.div ht hz) hc hA hz h₆,
    test_ok hp ha hr hb (hq.div ht hz) hc hB hz h₇⟩

end Quantitative.Model
#print axioms Quantitative.Model.verify_ok
