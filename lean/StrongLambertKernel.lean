import StrongLambertSelect
import StrongRateClosure
import StrongSphereReduction

noncomputable section
open Real Set Filter Topology Quantitative.Angle Quantitative.Code
namespace Quantitative.Lambert

def GridRate : Prop := ∀ P : ℝ, 2 ≤ P → ∀ a : ℝ, 0 < a → a < cutoffAt (X P) →
  KernelRate a (L (X P)+G P)

def errorAt (x : ℝ) :=
  if 1.02 ≤ x then 2.08*exp (-8*x)
  else if 0.83 ≤ x then 2.3*exp (-8*x)
  else if 0.61 ≤ x then 4.1*exp (-8*x)
  else L 0.61+4.1*exp (-8*0.61)-L x

theorem error_bounds : Remainder errorAt := by
  constructor <;> intro x h <;> unfold errorAt <;>
    split_ifs <;> linarith [exp_pos (-8*x)]

theorem rate_at (h : GridRate) {T D c x : ℝ} (he : Endpoint T D c)
    (hx : 1/2 < x) (hd : D ≤ x) : KernelRate (cutoffAt x) (L x+c*exp (-8*x)) := by
  apply KernelRate.close
  intro ε hε
  have hc : ContinuousAt (fun y => L y+c*exp (-8*y)) x := by
    unfold L
    fun_prop (disch := linarith)
  have hl : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  have ht := hc.eventually (gt_mem_nhds (show L x+c*exp (-8*x) < L x+c*exp (-8*x)+ε
    by linarith))
  obtain ⟨y,hy,hu⟩ := (hl.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨P,hP,hX,hG⟩ := he.hit (hd.trans hy.le)
  refine ⟨_,_,le_rfl,?_,h P (he.start.trans hP) _ (cutoff_positive hx) ?_⟩
  · rw [hX]
    exact (add_le_add_right hG _).trans (le_of_lt hu)
  · rw [hX]
    exact cutoff_increasing (by linarith) hy

theorem sphere_rates (h : GridRate) : SphereRates errorAt := by
  intro x hx
  unfold errorAt
  split_ifs with h₂ h₁ h₀
  · exact rate_at h start_2 hx h₂
  · exact rate_at h start_1 hx h₁
  · exact rate_at h start_0 hx h₀
  obtain ⟨P,hP,hX,hG⟩ := start_0.hit le_rfl
  apply KernelRate.close
  intro ε hε
  refine ⟨_,_,le_rfl,?_,h P hP _ (cutoff_positive hx) ?_⟩
  · rw [hX]
    linarith
  · rw [hX]
    exact cutoff_increasing (by linarith) (lt_of_not_ge h₀)

theorem grid_bound (h : GridRate) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  (kernel_certificate error_bounds (sphere_rates h)).1

end Quantitative.Lambert
#print axioms Quantitative.Lambert.error_bounds
#print axioms Quantitative.Lambert.sphere_rates
#print axioms Quantitative.Lambert.grid_bound
