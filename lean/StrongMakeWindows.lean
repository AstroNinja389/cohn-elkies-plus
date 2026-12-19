import StrongShapeWindows

/-! Discharge both infinite families of radial tail inequalities in
Windows from the lower saddle estimates and one bound on the boundary. -/
noncomputable section
open Real Filter Quantitative.Central
namespace Quantitative.Tail

theorem make_windows {P : ℂ → ℂ} (hP : Potential P) {δ a b t K c : ℝ} (hd : 0 < δ)
    (ha : 0 < a) (hb : a ≤ b) (htop : b < t) (hu : t < 1+4*δ)
    (hk : peak (1+4*δ) < K) (hk' : -5e-10 ≤ K)
    (hc : 0 < c) (hp : ∀ s : ℝ, (P (Path.xy s (-2))).re ≤ -9e-10-c*s^2) :
    ∀ᶠ d : ℕ in atTop, PositiveWindows P d δ a b t K →
      Nonempty (Windows (family P) (family (test δ)) d) := by
  obtain ⟨q,hq,hq'⟩ := window_ratio (ha.trans_le hb) htop
  have ht := (ha.trans_le hb).trans htop
  have hq₂ : 1 < q^2 := by nlinarith
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt ((1+4*δ)/t) hq₂
  have hshift : 1+4*δ ≤ t*(q^L)^2 := by
    rw [← pow_mul,mul_comm L,pow_mul,mul_comm t]
    exact ((div_lt_iff₀ ht).mp hL).le
  obtain ⟨n₁,h₁⟩ := (main_rates ha hc hp).profile_bound hP hq
    (show (0:ℝ) < 1e-10 by norm_num)
  let η := (K-peak (1+4*δ))/2
  have he : 0 < η := by unfold η; linarith
  obtain ⟨n₂,h₂⟩ := (test_rates hd).profile_bound (test_potential hd) hq he
  have he' : peak (1+4*δ)+η < K := by unfold η; linarith
  filter_upwards [eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_gt_atTop 0,
    start_large ha,pay_main,shifted_floor he' L]
      with d hd₁ hd₂ hd₀ hl hm hpay
  intro h
  have hs : start d a ≤ start d b := by unfold start; gcongr
  have h₀ := start_pos hd₀ ha
  have h₃ := shape_start hd₀ ha.le
  have h₄ := shape_start hd₀ (ha.trans_le hb).le
  have h₅ : shape d (start d b*q) = t := by rw [shape_mul,h₄,hq']
  have h₆ := zero_lt_one.trans hq
  refine ⟨⟨start d a,start d b,q,floor d (-5e-10),floor d K,
    hl,hs,hq,floor_pos _ _,floor_mono d hk',?_,?_,?_,?_,?_,?_⟩⟩
  · intro r hr hr'
    exact h.main r hr ((shape_strict hd₀ hr.le hr').trans_eq h₃)
  · intro r hr hr'
    exact h.test r hr (((shape_strict hd₀ hr hr').trans_eq h₅).trans hu)
  · intro r hr hr'
    have hpos := h₀.trans_le hr
    exact h.first r hpos (h₃ ▸ shape_mono (d := d) h₀.le hr)
      ((shape_strict hd₀ hpos.le hr').trans_eq h₅)
  · intro r hr hr'
    have hpos := h₀.trans_le (hs.trans hr)
    exact h.peak r hpos (h₄ ▸ shape_mono (d := d) (h₀.trans_le hs).le hr)
      ((shape_strict hd₀ hpos.le hr').trans_eq h₅)
  · intro i r hr
    have hu := mul_pos h₀ (pow_pos h₆ i)
    have hx := shape_mono (d := d) hu.le hr
    rw [shape_mul,h₃] at hx
    have hy := h₁ d hd₁ hd₀ i r (hu.trans_le hr) hx
    rw [show (-9e-10:ℝ)+1e-10 = -8e-10 by norm_num] at hy
    refine (neg_le_abs _).trans (hy.trans ?_)
    rw [mul_right_comm (budget d/2)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  intro i r hr
  have hu := mul_pos (mul_pos (h₀.trans_le hs) h₆) (pow_pos h₆ i)
  have hx := shape_mono (d := d) hu.le hr
  rw [shape_mul,h₅] at hx
  have hrp := hu.trans_le hr
  rcases lt_or_ge (shape d r) (1+4*δ) with ht' | ht'
  · have hh : 0 ≤ profile (family (test δ)) d r :=
      mul_nonneg (pow_nonneg hrp.le _) (h.test r hrp.le ht')
    exact (neg_nonpos.mpr hh).trans (mul_nonneg (by positivity) (floor_pos _ _).le)
  have hy := h₂ d hd₂ hd₀ (i-L) r hrp (shifted_index hshift hx ht')
  exact (neg_le_abs _).trans (hy.trans (hpay i))

end Quantitative.Tail
#print axioms Quantitative.Tail.make_windows
