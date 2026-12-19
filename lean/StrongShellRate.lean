import StrongGramClass

/-! Rates for a single shell. Below the threshold the rate is zero,
including the boundary and the zero residual. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset Quantitative.Angle
namespace Quantitative.Code

def ShellBound (m : ℕ) (x δ T : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → Space m), Thin v x δ →
    (Fintype.card I : ℝ) ≤ exp (dim m*T)

def ShellRate (x T : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ShellBound m x δ (T+η)

variable {x T U : ℝ}

theorem ShellRate.mono (h : ShellRate x T) (hu : T ≤ U) : ShellRate x U := by
  intro η hη
  obtain ⟨δ,hd,he⟩ := h η hη
  refine ⟨δ,hd,?_⟩
  filter_upwards [he] with m hm
  intro I _ v hv
  exact (hm v hv).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) (dim_pos m).le))

theorem small_rate (hx : x ≤ 1/2) : ShellRate x 0 := by
  intro η hη
  obtain ⟨δ,hd,he⟩ := small_ball hη
  refine ⟨δ,hd,?_⟩
  filter_upwards [he] with m hm
  intro I _ v hv
  rw [zero_add]
  exact hm v (fun i => by linarith [(abs_le.mp (hv.norms i)).2]) hv.sep

theorem KernelRate.shell (hx : 1/2 < x) (h : KernelRate (cutoffAt x) T) :
    ShellRate x T := by
  intro η hη
  have hp : 0 < η/2 := by positivity
  obtain ⟨A,γ,hA,hg,he⟩ := h (η/2) hp
  have hn : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,ha⟩ := (hn.and ((allow_eventually hx hA).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hd,?_⟩
  filter_upwards [he,absorb ((1-A)/γ) hp] with m hm hh
  obtain ⟨f,hf⟩ := hm
  intro I _ v hv
  have h₀ := hf.bound.size (hv.directions ha hf.positive) hf.centered
    (exp_pos _).le
  refine h₀.trans ?_
  have h₁ : (1-A)/γ ≤ exp (dim m * (η/2)) := by
    refine le_trans ?_ hh
    exact le_mul_of_one_le_right (div_nonneg (sub_nonneg.mpr hf.strict.le) hg.le)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  unfold rate
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

def exponent (g : ℝ → ℝ) (x : ℝ) := if x ≤ 1/2 then 0 else L x + g x

theorem shell_rate {g : ℝ → ℝ} (h : SphereRates g) (x : ℝ) :
    ShellRate x (exponent g x) := by
  unfold exponent
  split
  · exact small_rate ‹_›
  · have hx : 1/2 < x := lt_of_not_ge ‹_›
    exact (h x hx).shell hx

end Quantitative.Code
#print axioms Quantitative.Code.small_rate
#print axioms Quantitative.Code.KernelRate.shell
#print axioms Quantitative.Code.shell_rate
