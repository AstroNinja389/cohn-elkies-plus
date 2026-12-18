import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Choosing a shell

The observation measure can have arbitrary total mass. The quantities `M`, `C`,
and `q` denote the retained mass, normalized phase modulus and bad-pair
probability. Their moment estimates are inputs. In the paper use `K = k^2`.
-/

noncomputable section
open MeasureTheory Real Set Filter
namespace GaussianPacking.ShellChoice

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {M C q : Ω → ℝ} {U L δ η γ : ℝ} {K : ℕ}

/-- The four integral bounds after restriction to the shell. No assumption on `μ univ`. -/
structure Moments (μ : Measure Ω) (M C q : Ω → ℝ) (U L δ : ℝ) : Prop where
  mass_nonneg : ∀ᵐ w ∂μ, 0 ≤ M w
  phase_range : ∀ᵐ w ∂μ, C w ∈ Icc 0 1
  bad_range : ∀ᵐ w ∂μ, q w ∈ Icc 0 1
  mass_int : Integrable M μ
  square_int : Integrable (fun w => M w ^ 2) μ
  phase_meas : AEStronglyMeasurable C μ
  bad_meas : AEStronglyMeasurable q μ
  mass_le : (∫ w, M w ∂μ) ≤ 1
  square_le : (∫ w, M w ^ 2 ∂μ) ≤ U
  phase_ge : L ≤ ∫ w, M w ^ 2 * C w ∂μ
  bad_le : (∫ w, M w ^ 2 * q w ∂μ) ≤ δ

private lemma weighted_int {p : Ω → ℝ} (hM : Integrable (fun w => M w ^ 2) μ)
    (hp : AEStronglyMeasurable p μ) (hr : ∀ᵐ w ∂μ, p w ∈ Icc 0 1) :
    Integrable (fun w => M w ^ 2 * p w) μ := by
  apply hM.mono' (hM.aestronglyMeasurable.mul hp)
  filter_upwards [hr] with w hw
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw.1)]
  exact mul_le_of_le_one_right (sq_nonneg _) hw.2

/-- Outside the target set, the three terms pay respectively for low mass,
small phase modulus and too many exceptional pairs. -/
lemma discarded {m c p : ℝ} (hm : 0 ≤ m) (hc : c ≤ 1) (hp : 0 ≤ p)
    (hη : 0 < η) (hγ : 0 < γ) (h : ¬ (η ≤ m ∧ η ≤ c ∧ p ≤ γ * c^K)) :
    m^2*c ≤ η*m + η*m^2 + (m^2*p)/(γ * η^K) := by
  have hd : 0 < γ * η^K := by positivity
  have hp' : 0 ≤ m^2*p/(γ * η^K) := by positivity
  have hc' : m^2*c ≤ m^2 := mul_le_of_le_one_right (sq_nonneg _) hc
  rcases lt_or_ge m η with hlow | hm'
  · linarith [mul_le_mul_of_nonneg_right hlow.le hm, mul_nonneg hη.le (sq_nonneg m)]
  rcases lt_or_ge c η with hlow | hc''
  · linarith [mul_le_mul_of_nonneg_left hlow.le (sq_nonneg m), mul_nonneg hη.le hm]
  have hbad : γ * c^K < p := lt_of_not_ge fun hh => h ⟨hm', hc'', hh⟩
  have hlarge : γ * η^K ≤ p :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hc'' K) hγ.le).trans hbad.le
  have hlast : m^2 ≤ m^2*p/(γ * η^K) :=
    (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hlarge (sq_nonneg m))
  exact hc'.trans (hlast.trans (le_add_of_nonneg_left (by positivity)))

/-- The set of simultaneous witnesses has positive measure. The case `K=0`
is allowed, and no independence of the three functions is required. -/
theorem positive_measure (H : Moments μ M C q U L δ) (hη : 0 < η) (hγ : 0 < γ)
    (hgap : η * (1 + U) + δ / (γ * η^K) < L) :
    0 < μ {w | η ≤ M w ∧ η ≤ C w ∧ q w ≤ γ * C w^K} := by
  by_contra! h
  have hmiss : ∀ᵐ w ∂μ, ¬ (η ≤ M w ∧ η ≤ C w ∧ q w ≤ γ * C w^K) := by
    rw [ae_iff]
    simpa only [not_not] using le_antisymm h (bot_le)
  have hpt : (fun w => M w^2 * C w) ≤ᵐ[μ]
      (fun w => η * M w + η * M w^2 + M w^2*q w/(γ * η^K)) := by
    filter_upwards [H.mass_nonneg, H.phase_range, H.bad_range, hmiss] with w hm hc hq hw
    exact discarded hm hc.2 hq.1 hη hγ hw
  have hi := (H.mass_int.const_mul η).add (H.square_int.const_mul η)
  have hj := (weighted_int H.square_int H.bad_meas H.bad_range).div_const (γ * η^K)
  have hc := weighted_int H.square_int H.phase_meas H.phase_range
  have hm := H.phase_ge.trans (integral_mono_ae hc (hi.add hj) hpt)
  rw [integral_add' hi hj, integral_add' (H.mass_int.const_mul η) (H.square_int.const_mul η),
    integral_const_mul, integral_const_mul, integral_div] at hm
  have hb : (∫ w, M w^2*q w ∂μ)/(γ*η^K) ≤ δ/(γ*η^K) :=
    div_le_div_of_nonneg_right H.bad_le (by positivity)
  linarith [mul_le_mul_of_nonneg_left H.mass_le hη.le,
    mul_le_mul_of_nonneg_left H.square_le hη.le]

theorem shell_choice (H : Moments μ M C q U L δ) (hη : 0 < η) (hγ : 0 < γ)
    (hgap : η * (1 + U) + δ / (γ * η^K) < L) :
    ∃ w, η ≤ M w ∧ η ≤ C w ∧ q w ≤ γ * C w^K :=
  nonempty_of_measure_ne_zero (positive_measure H hη hγ hgap).ne'

#print axioms discarded
#print axioms positive_measure
#print axioms shell_choice


/-- A dimension-free numerical choice of thresholds. When `r → ∞` and `r = o(n)`
these thresholds are subexponential and `q/C^K` tends to zero. -/
theorem exponential_gap {r : ℝ} (hr : 1 ≤ r) (hU : U ≤ exp r) (hL : exp (-r) ≤ L)
    (hδ : δ ≤ exp (-(4*(K:ℝ)+4)*r)) :
    exp (-4*r) * (1+U) + δ / (exp (-r) * exp (-4*r)^K) < L := by
  have htail : δ / (exp (-r) * exp (-4*r)^K) ≤ exp (-3*r) := by
    rw [div_le_iff₀ (by positivity), ← exp_natCast_mul, ← exp_add, ← exp_add]
    exact hδ.trans_eq (by congr 1; ring)
  have hmass : exp (-4*r) * (1+U) ≤ exp (-3*r) + exp (-3*r) := by
    rw [mul_add, mul_one]
    refine add_le_add (exp_le_exp.mpr (by linarith)) ?_
    refine (mul_le_mul_of_nonneg_left hU (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hlarge : 3 < exp (2*r) := by
    rw [two_mul, exp_add]
    nlinarith [add_one_le_exp r]
  have hsmall := mul_lt_mul_of_pos_right hlarge (exp_pos (-3*r))
  rw [← exp_add, show 2*r + -3*r = -r by ring] at hsmall
  linarith

theorem exponential_shell_choice {r : ℝ} (H : Moments μ M C q U L δ)
    (hr : 1 ≤ r) (hU : U ≤ exp r) (hL : exp (-r) ≤ L)
    (hδ : δ ≤ exp (-(4*(K:ℝ)+4)*r)) :
    ∃ w, exp (-4*r) ≤ M w ∧ exp (-4*r) ≤ C w ∧ q w ≤ exp (-r) * C w^K :=
  shell_choice H (exp_pos _) (exp_pos _) (exponential_gap hr hU hL hδ)

#print axioms exponential_gap
#print axioms exponential_shell_choice

end GaussianPacking.ShellChoice
