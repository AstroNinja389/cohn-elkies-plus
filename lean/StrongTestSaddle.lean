import StrongSaddlePhase

/-! No inverse function theorem is needed for the auxiliary profile.
Use the intermediate value theorem on three intervals of depths. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

def value (P : ℂ → ℂ) (T : ℝ → ℝ) (y : ℝ) :=
  weightShift (T y) + (phase P (T y) (-y) 0).re

structure TestData (δ a : ℝ) (p : Bounds) (T : ℝ → ℝ) : Prop where
  positive : 0 < δ
  range : 0 < a
  order : a < 1+4*δ
  small : -5e-10 < peak (1+4*δ)
  cont : ContinuousOn T (Icc 0 2)
  start : T 0 = 1+4*δ
  stop : T 2 ≤ 0
  cut : T 0.002 ≤ a
  station : ∀ y ∈ Icc 0 2, 0 ≤ T y →
    Peak p (phase (test δ) (T y) (-y)) (phase (test δ) (T y) (-y) 0).re
  near : ∀ y ∈ Icc 0 0.002, a ≤ T y → T y < 1+4*δ →
    -4.9e-10 ≤ value (test δ) T y
  continuous : ∀ y ∈ Ioo 0 2, 0 < T y → ContinuousAt (value (test δ) T) y
  improvement : ∀ᶠ y : ℝ in 𝓝[>] 0,
    T y < 1+4*δ ∧ peak (1+4*δ) < value (test δ) T y

variable {δ a : ℝ} {p : Bounds} {T : ℝ → ℝ}

theorem TestData.hit (h : TestData δ a p T) {x : ℝ} (hl : 0 ≤ x) (hu : x < 1+4*δ) :
    ∃ y ∈ Icc (0:ℝ) 2, T y = x :=
  intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2) h.cont
    (show x ∈ Icc (T 2) (T 0) from ⟨h.stop.trans hl,h.start.symm ▸ hu.le⟩)

theorem TestData.early (h : TestData δ a p T) {x : ℝ} (hl : a ≤ x) (hu : x < 1+4*δ) :
    ∃ y ∈ Icc (0:ℝ) 2, T y = x ∧ -4.9e-10 ≤ value (test δ) T y := by
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 0.002)
    (h.cont.mono (Icc_subset_Icc le_rfl (by norm_num)))
    (show x ∈ Icc (T 0.002) (T 0) from ⟨h.cut.trans hl,by rw [h.start]; exact hu.le⟩)
  exact ⟨y,⟨hy.1,by linarith [hy.2]⟩,he,h.near y hy (he.symm ▸ hl) (he.symm ▸ hu)⟩

theorem TestData.interior (h : TestData δ a p T) :
    ∃ b c k : ℝ, a ≤ b ∧ b < c ∧ c < 1+4*δ ∧ peak (1+4*δ) < k ∧
      ∀ x ∈ Icc b c, ∃ y ∈ Icc (0:ℝ) 2, T y = x ∧ k ≤ value (test δ) T y := by
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 2) : ∀ᶠ y : ℝ in 𝓝 0, y < 2).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.improvement.and hs)
  change 0 < ε at hε
  let u := ε/2
  have hu₁ : 0 < u := by unfold u; positivity
  have hu₃ : u < ε := half_lt_self hε
  have hu₂ : u < 2 := (hd (show u ∈ Ioo 0 ε from ⟨hu₁,hu₃⟩)).2
  have h₁ : ∀ z ∈ Ioc (0:ℝ) u, T z < 1+4*δ ∧ peak (1+4*δ) < value (test δ) T z := by
    intro z hz
    exact (hd (show z ∈ Ioo 0 ε from ⟨hz.1,hz.2.trans_lt hu₃⟩)).1
  have h₂ : T u < 1+4*δ := (h₁ u ⟨hu₁,le_rfl⟩).1
  have h₃ : max a (T u) < 1+4*δ := max_lt h.order h₂
  obtain ⟨b,hb,hb'⟩ := exists_between h₃
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hb'
  let S := Icc 0 u ∩ T ⁻¹' Icc b c
  have ht := h.cont.mono (Icc_subset_Icc le_rfl (show u ≤ 2 by linarith))
  have hm : IsCompact S := isCompact_Icc.of_isClosed_subset
    (ht.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) inter_subset_left
  have hit (x : ℝ) (hx : x ∈ Icc b c) : ∃ z ∈ S, T z = x := by
    obtain ⟨z,hz,hzx⟩ := intermediate_value_Icc' hu₁.le ht
      (show x ∈ Icc (T u) (T 0) from ⟨((le_max_right _ _).trans hb.le).trans hx.1,
        by rw [h.start]; exact hx.2.trans hc₂.le⟩)
    exact ⟨z,⟨hz,by simpa [hzx]⟩,hzx⟩
  have loc {z : ℝ} (hz : z ∈ S) : z ∈ Ioc 0 u := by
    refine ⟨hz.1.1.lt_of_ne ?_,hz.1.2⟩
    rintro rfl
    exact hc₂.not_ge (h.start ▸ (show T 0 ≤ c from hz.2.2))
  have hab := (le_max_left _ _).trans hb.le
  have cont : ContinuousOn (value (test δ) T) S := by
    intro z hz
    exact (h.continuous z ⟨(loc hz).1,by linarith [hz.1.2]⟩
      ((h.range.trans_le hab).trans_le hz.2.1)).continuousWithinAt
  obtain ⟨v,hv,_⟩ := hit b (left_mem_Icc.mpr hc₁.le)
  obtain ⟨z,hz,hmin⟩ := hm.exists_isMinOn ⟨v,hv⟩ cont
  refine ⟨b,c,_,hab,hc₁,hc₂,(h₁ z (loc hz)).2,?_⟩
  intro x hx
  obtain ⟨w,hw,he⟩ := hit x hx
  exact ⟨w,⟨hw.1.1,by linarith [hw.1.2]⟩,he,hmin hw⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.TestData.interior
