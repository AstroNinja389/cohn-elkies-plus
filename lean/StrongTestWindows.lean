import StrongTestSaddle
import StrongAssembly
import StrongExplicitBackground

noncomputable section
open Real Set Filter Topology MeasureTheory Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

def MainSign (P : ℂ → ℂ) (a : ℝ) (d : ℕ) :=
  ∀ r : ℝ, 0 < r → shape d r < a → 0 ≤ radial (family P) d 1 (r^2)

theorem TestData.windows {δ a : ℝ} {p : Bounds} {T : ℝ → ℝ} (h : TestData δ a p T)
    (P : ℂ → ℂ) (hm : ∀ᶠ d : ℕ in atTop, MainSign P a d) :
    ∃ b t K : ℝ, a ≤ b ∧ b < t ∧ t < 1+4*δ ∧ peak (1+4*δ) < K ∧ -5e-10 ≤ K ∧
      ∀ᶠ d : ℕ in atTop, PositiveWindows P d δ a b t K := by
  obtain ⟨b,t,k,hb,ht,hu,hk,hpeak⟩ := h.interior
  obtain ⟨K,hK,hK'⟩ := exists_between hk
  let ε := min 1e-11 (k-K)
  have he : 0 < ε := lt_min (by norm_num) (sub_pos.mpr hK')
  refine ⟨b,t,K,hb,ht,hu,hK,(h.small.trans hK).le,?_⟩
  filter_upwards [hm,p.lower he,eventually_gt_atTop 0] with d hmain hl hd
  have lower (r y : ℝ) (hy : y ∈ Icc (0:ℝ) 2) (hy' : T y = shape d r) :
      exp ((d/2:ℝ)*((phase (test δ) (T y) (-y) 0).re-ε)) ≤
        radial (family (test δ)) d 1 (r^2) := by
    have hh : 0 ≤ T y := by rw [hy',shape]; positivity
    have hs : -y ∈ Icc (-2:ℝ) 0 := by constructor <;> linarith [hy.1,hy.2]
    rw [radial_eq (test_potential h.positive) hd r hs,← hy']
    exact hl _ _ (h.station y hy hh)
  have pos (r y A : ℝ) (hr : 0 < r) (hy : y ∈ Icc (0:ℝ) 2) (hy' : T y = shape d r)
      (hx : A+ε ≤ value (test δ) T y) :
      floor d A ≤ profile (family (test δ)) d r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower r y hy hy') (pow_nonneg hr.le _))
    rw [weighted_eq hd hr,← hy']
    apply floor_mono
    unfold value at hx
    linarith only [hx]
  refine ⟨hmain,?_,?_,?_⟩
  · intro r hr hr'
    obtain ⟨y,hy,hy'⟩ := h.hit (by unfold shape; positivity) hr'
    exact (exp_pos _).le.trans (lower r y hy hy')
  · intro r hr hr₁ hr₂
    obtain ⟨y,hy,hy',hx⟩ := h.early hr₁ (hr₂.trans hu)
    exact pos r y _ hr hy hy' (by linarith only [hx,show ε ≤ 1e-11 from min_le_left _ _])
  intro r hr hr₁ hr₂
  obtain ⟨y,hy,hy',hx⟩ := hpeak _ ⟨hr₁,hr₂.le⟩
  exact pos r y _ hr hy hy' (by linarith only [hx,show ε ≤ k-K from min_le_right _ _])

open Quantitative.Angle in
theorem explicit_windows {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z)
    {δ a : ℝ} {p : Bounds} {T : ℝ → ℝ} (h : TestData δ a p T)
    (hmain : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      (∀ᶠ d : ℕ in atTop, MainSign (mainP Kernel.U σ) a d) ∧
      ∃ u v E : ℝ, 0 < u ∧ 0 < v ∧ 0 ≤ E ∧
        ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode (family (mainP Kernel.U σ)) d) u v E) :
    WindowEstimates := by
  obtain ⟨σ,hσ,hm,u,v,E,hu,hv,he,h₀⟩ := (Kernel.physical_data.and hmain).exists
  obtain ⟨b,t,K,hb,ht,ht',hK,hK',hpos⟩ := h.windows _ hm
  exact assemble_windows hk hg hs hc hσ h.positive h.range hb ht ht' hK hK' hpos hu hv he h₀

end Quantitative.Saddle
#print axioms Quantitative.Saddle.explicit_windows
