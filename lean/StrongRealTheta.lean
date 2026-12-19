import StrongRadialSum

/-! The real theta estimate of §2 on every compact subinterval of
the positive axis. The off-diagonal estimate also holds above one. -/
noncomputable section
open Real Filter Topology Quantitative.Angle Quantitative.Code
namespace Quantitative.FourPoint

theorem absorb_tail {A N D C E q : ℝ} (hn : 0 ≤ N) (hc : 0 ≤ C) (he : 1 ≤ E)
    (hq : q ≤ 1/2) (hd : q*D ≤ 1) (h : A ≤ N*D + C*(N*E) + q*A) :
    A ≤ N*(D + 2*(C+1)*E) := by
  rcases le_total A (N*D) with ha | ha
  · have h₀ : 0 ≤ E := by linarith
    exact ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hn)
  linarith only [h,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hd hn,mul_le_mul_of_nonneg_left he hn]

theorem real_cell (p : Cell) (hne : p.sites.Nonempty)
    {η a b T δ : ℝ} {s : Finset ℝ} (h : PhysicalRate p.dim (T+1) η) (hs : Bins s T δ)
    (hη : 0 < η) (ha : 0 < a) (hb : a ≤ b) (he : a*δ ≤ π*η)
    (hu : 2*π*(2+b) ≤ a*T) :
    a ^ (p.dim/2 : ℝ) * (p.gaussianSum a).re ≤
      a ^ (p.dim/2 : ℝ) + 2*((s.card : ℝ)+1)*exp (p.dim*(2*η)) := by
  have hl := (p.real_limit ha).const_mul (a ^ (p.dim/2 : ℝ))
  refine le_of_tendsto hl (Eventually.of_forall fun m => ?_)
  rw [← mul_div_assoc,div_le_iff₀ (p.copies_pos hne _),mul_comm _ (Fintype.card (p.Copies m) : ℝ)]
  exact absorb_tail (p.copies_pos hne _).le (Nat.cast_nonneg _)
    (one_le_exp_iff.mpr (by positivity))
    (tail_small p.positive (ha.trans_le hb)) (tail_diagonal _ ha hb)
    (radial_sum h hs (p.sample m) (p.sample_sep m) p.positive ha he hu)

theorem const_absorb (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, C ≤ exp (d*η) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/η))] with d hd
  exact ((div_le_iff₀ hη).mp hd).trans (by linarith [add_one_le_exp (d*η)])

theorem real_theta {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {η l b : ℝ} (hη : 0 < η) (hl : 0 < l) (hb : 0 < b) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty →
    ∀ a : ℝ, l ≤ a → a ≤ b →
      a^(p.dim/2 : ℝ) * ((p.gaussianSum a).re-1) ≤ exp (p.dim*η) := by
  let T := 1+2*π*(2+b)/l
  let δ := min 1 (π*(η/4)/b)
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,h⟩ := bins T hd (min_le_left _ _)
  have hr := physical_rate hg hs (show 1 ≤ T+1 by linarith) (show 0 < η/4 by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (hr.and (const_absorb (2*((s.card:ℝ)+1)) (show 0 < η/2 by positivity)))
  refine ⟨n,?_⟩
  intro p hp hne a ha hu
  have he : a*δ ≤ π*(η/4) := by
    refine le_trans (mul_le_mul_of_nonneg_right hu hd.le) ?_
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (min_le_right _ _)
  have ht' : 2*π*(2+b) ≤ a*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ T))
    unfold T
    field_simp
    linarith
  have hi := real_cell p hne (hn _ hp).1 h (by positivity) (hl.trans_le ha) hu he ht'
  have hj := mul_le_mul_of_nonneg_right (hn _ hp).2 (exp_pos (p.dim*(2*(η/4)))).le
  rw [← exp_add,show p.dim*(η/2)+p.dim*(2*(η/4)) = p.dim*η by ring] at hj
  linarith only [hi,hj]

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.real_cell
#print axioms Quantitative.FourPoint.real_theta
