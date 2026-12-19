import StrongThetaComparison

/-! A dimension-uniform real-axis estimate down to arbitrarily small a.
For the central arc one can freeze the parameter at π/2 and exploit
separation. No new count in thin annuli is needed. -/
noncomputable section
open Real Filter Quantitative.Angle
namespace Quantitative.FourPoint

def normalizedOff (p : Cell) (a : ℝ) :=
  a^(p.dim/2:ℝ)*((p.gaussianSum a).re-1)

theorem normalized_small (p : Cell) (hne : p.sites.Nonempty)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    normalizedOff p a ≤ 1 + normalizedOff p 1 := by
  have hh := p.theta_normalized hne ha hu
  rw [Real.one_rpow] at hh
  rw [normalizedOff,normalizedOff,Real.one_rpow,mul_sub,mul_one]
  linarith only [hh,rpow_nonneg ha.le (p.dim/2:ℝ)]

theorem global_theta {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty →
    ∀ a : ℝ, 0 < a → a ≤ π/2 → normalizedOff p a ≤ exp ((p.dim/2:ℝ)*η) := by
  obtain ⟨n₁,h₁⟩ := real_theta hg hs (show 0 < η/4 by positivity) one_pos
    (show 0 < π/2 by positivity)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.1 (const_absorb 2 (show 0 < η/4 by positivity))
  refine ⟨n₁+n₂,?_⟩
  intro p hd hne a ha hu
  have hk : 1 ≤ exp (p.dim*(η/4)) := one_le_exp_iff.mpr (by positivity)
  have he : normalizedOff p a ≤ 2*exp (p.dim*(η/4)) := by
    rcases le_total a 1 with hl | hl
    · refine (normalized_small p hne ha hl).trans ?_
      rw [two_mul]
      exact add_le_add hk (h₁ p (by omega) hne 1 le_rfl (by linarith [pi_gt_three]))
    · rw [two_mul]
      exact (h₁ p (by omega) hne a hl hu).trans (le_add_of_nonneg_right (exp_pos _).le)
  refine he.trans ((mul_le_mul_of_nonneg_right (h₂ p.dim (by omega)) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  ring

theorem frozen {p : Cell} (hne : p.sites.Nonempty) {z : ℂ} {a η : ℝ}
    (ha : 0 < a) (hb : a ≤ z.re)
    (ht : normalizedOff p a ≤ exp ((p.dim/2:ℝ)*η)) (H : ℝ) :
    exp ((p.dim/2:ℝ)*H)*‖p.gaussianSum z-1‖ ≤
      exp ((p.dim/2:ℝ)*(H-log a+2*(a-z.re)/π+η)) := by
  have hh := (p.gaussian_off (ha.trans_le hb) hne).trans (p.theta_gap hne ha hb)
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  have hi := mul_le_mul_of_nonneg_left ht (exp_pos
    ((p.dim/2:ℝ)*(H-log a+2*(a-z.re)/π))).le
  rw [normalizedOff,rpow_def_of_pos ha,← mul_assoc,← exp_add,← exp_add] at hi
  rw [← mul_assoc,← exp_add]
  convert hi using 1 <;> ring_nf

def excess (u : ℝ) := if u < 1 then rate u else 0

def arcRate (z : ℂ) (H : ℝ) :=
  H-log (π/2)+1-2*z.re/π+excess (2*z.re/π)

theorem arc_theta {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty → ∀ z : ℂ, 0 < z.re → ∀ H : ℝ,
      exp ((p.dim/2:ℝ)*H)*‖p.gaussianSum z-1‖ ≤ exp ((p.dim/2:ℝ)*(arcRate z H+η)) := by
  obtain ⟨n,hn⟩ := global_theta hg hs hη
  refine ⟨n,?_⟩
  intro p hd hne z hz H
  have hu : 2*z.re/π < 1 ↔ z.re < π/2 := by rw [div_lt_iff₀ pi_pos]; constructor <;> intro <;> linarith
  unfold arcRate excess
  simp only [hu]
  split
  · rename_i h
    refine (frozen hne hz le_rfl (hn p hd hne _ hz h.le) H).trans_eq ?_
    unfold rate
    rw [log_div (by positivity) pi_pos.ne',log_div (by positivity) (by norm_num),
      log_mul (by norm_num) hz.ne']
    ring_nf
  · rename_i h
    have ha : 0 < π/2 := by positivity
    refine (frozen hne ha (le_of_not_gt h) (hn p hd hne _ ha le_rfl) H).trans_eq ?_
    congr 2
    field_simp
    ring

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.global_theta
#print axioms Quantitative.FourPoint.arc_theta
