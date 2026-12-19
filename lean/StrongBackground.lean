import StrongQMargin
import StrongQReflection
import StrongPhysicalIntegral

/-! The estimates required of the unscaled strip potential in physical space. -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central

structure Background (U : ℂ → ℂ) : Prop where
  stripDiff : ∀ w ∈ strip, |w.re| < 1 → DifferentiableAt ℂ U w
  wallDiff : ∀ w ∈ wall, DifferentiableAt ℂ U w
  reflect : ∀ s : ℝ, U (↑(-s:ℝ)) = conj (U s)
  origin : 0 ≤ (U 0).re
  localBound : localUpper U
  bounded : ∃ K : ℝ, ∀ w ∈ wall, (U w).re ≤ K
  bottom : ∀ s : ℝ, (U (Path.xy s (-2))).re ≤ 0
  outer : ∀ s : ℝ, |s| ≤ 4.3 ∨ 5.3 ≤ |s| → (U s).re ≤ 1e-24
  left : ∀ w ∈ Rectangle.panel, w.re = 4.3 → 1e6*(U w).re ≤ 255*(-w.im)+1e-40
  right : ∀ w ∈ Rectangle.panel, w.re = 5.3 → 1e6*(U w).re ≤ 74*(-w.im)+1e-40
  base : ∀ w ∈ Rectangle.panel, w.im = -1/2 → 1e6*(U w).re ≤ 62
  far : ∀ w ∈ Rectangle.panel, w.im = -1/2 → 5.2 ≤ w.re → 1e6*(U w).re ≤ 32

def mainP (U : ℂ → ℂ) (σ : ℝ) := perturbed U Q σ

theorem mainP_re (U : ℂ → ℂ) (σ : ℝ) (w : ℂ) :
    (mainP U σ w).re = (U w).re-(U 0).re+β*w.im-γ*(w.re^2-w.im^2)+
      height*((Q (offset σ w)).re-(Q (-I*σ)).re) := by
  simp only [mainP,perturbed,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    pow_two]
  ring

theorem γ_pos : 0 < γ := by norm_num [γ]

variable {U : ℂ → ℂ} {σ : ℝ}

theorem Background.wall_diff (h : Background U) (hp : 0 < σ) {w : ℂ} (hw : w ∈ wall) :
    DifferentiableAt ℂ (mainP U σ) w := by
  have hd : DifferentiableAt ℂ (offset σ) w := by unfold offset; fun_prop
  have hh := (Q_diff (.inl (offset_lower hp hw.2).ne)).comp w hd
  have hu := h.wallDiff w hw
  unfold mainP perturbed
  exact (((hu.sub_const _).sub (by fun_prop)).sub (by fun_prop)).add
    ((hh.sub_const _).const_mul _)

theorem Background.potential (h : Background U) (hp : 0 < σ) : Potential (mainP U σ) := by
  refine ⟨fun _ hw => h.wall_diff hp hw,?_⟩
  obtain ⟨K,hk⟩ := h.bounded
  refine ⟨K+4*γ+height*(5.3-(Q (-I*σ)).re),γ,γ_pos,?_⟩
  intro w hw
  have ht := (Complex.re_le_norm _).trans (Q_bound (.inl (offset_lower hp hw.2)))
  have hh : 0 ≤ height := by linarith [height_bounds.1]
  have hi : w.im^2 ≤ 4 := by nlinarith [hw.1,hw.2]
  rw [mainP_re]
  linarith only [hk w hw,h.origin,mul_le_mul_of_nonneg_left ht hh,
    mul_le_mul_of_nonneg_left hi γ_pos.le,
    mul_nonpos_of_nonneg_of_nonpos (by norm_num [β] : 0 ≤ β) hw.2]

theorem Background.detour (h : Background U) (hp : 0 < σ) (hs : Savings σ) :
    Rectangle.Perturbation U (mainP U σ) := by
  refine ⟨?_,h.left,h.right,h.base,h.far,?_⟩
  · intro w hw
    exact (h.wall_diff hp (w := w) ⟨by linarith [hw.2.1],hw.2.2⟩).differentiableWithinAt
  intro w hw
  have hx : 4.3 ≤ w.re := hw.1.1.1
  have hy : w.im ≤ 0 := hw.1.2.2
  have he := hs w hy (.inr (.inl (by linarith [le_abs_self w.re])))
  have hh : 0 ≤ w.re^2-w.im^2 := by nlinarith [hw.1.2.1]
  rw [mainP_re]
  linarith only [he,h.origin,mul_nonneg γ_pos.le hh,
    mul_nonpos_of_nonneg_of_nonpos (by norm_num [β] : 0 ≤ β) hy]

theorem Background.physical (h : Background U) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, PhysicalData (mainP U σ) (scale*R) γ := by
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  filter_upwards [hp,savings_small,central_crossing h.stripDiff h.localBound] with σ hσ hs hc
  refine ⟨h.potential hσ,P_reflect h.reflect hσ,(mul_pos scale_pos R_pos).le,
    by unfold R; linarith [scale_bounds.2],γ_pos,?_,?_,hc,U,h.detour hσ hs⟩
  · intro s
    have he := hs (Path.xy s (-2)) (by rw [Path.xy_im]; norm_num) (.inr (.inr (Path.xy_im _ _)))
    rw [mainP_re,Path.xy_re,Path.xy_im]
    unfold β γ
    linarith only [he,h.origin,h.bottom s]
  intro s hx hu
  have he := hs s (by simp) (.inl ⟨rfl,hx⟩)
  rw [mainP_re,Complex.ofReal_im,Complex.ofReal_re]
  linarith only [he,h.origin,h.outer s hu]

end Quantitative.Central
#print axioms Quantitative.Central.Background.physical
