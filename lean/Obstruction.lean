import FiniteEnergy
import ShortClosing

/-! A finite obstruction at the frequencies of the short paper.
The point count is an explicit hypothesis. X denotes P² and k is 2*m. -/
noncomputable section
open Real GaussianAmplification ShortClosing

namespace PackingFinite

def countRate (X k C : ℝ) :=
  -(1/2) * log (exp 1 / (2 * u X k)) + err C X k

/-- The saving per dimension, allowing a small perturbation of the frequency. -/
theorem margin {X k C b t : ℝ} (hX : 4 ≤ X) (hC : 0 ≤ C) (hCX : 600*C ≤ X)
    (hK : exp (2*X) ≤ k) (hK' : k ≤ 2 * exp (2*X))
    (hb : 0 < b) (h : b = tanh (2*X*b))
    (ht : 1/2 ≤ t) (ht' : t ≤ b + exp (-(4*X))/4) :
    log (exp 1 * GaussianCS.width (u X k) t / t) / 2 + countRate X k C
      ≤ -(exp (-(4*X))/8) := by
  have hx : 0 < X := by linarith
  have hk := lt_of_lt_of_le (exp_pos _) hK
  have ht0 : 0 < t := by linarith
  have hu : 0 < u X k := by unfold u; positivity
  have hq : 0 < Q X k t := by unfold Q; positivity
  have hh := (gap (by linarith : 1 ≤ X) hb h).2
  have hlog := log_le_sub_one_of_pos (show 0 < t + (u X k)^2 / t by positivity)
  change log (exp 1 * Q X k t / t) / 2 + _ ≤ _
  rw [mul_div_assoc, log_mul (exp_pos _).ne' (by positivity), log_exp]
  unfold countRate
  linarith [log_cancel hx hk ht0, small_u hX hK ht, error_bound hx hC hCX hK']

variable {α V : Type*} [Fintype α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At every finite dimension, the counting estimate implies a small
distance phase. B is the total additive log error in the count.
The radius excess D is for squared radii. -/
theorem cancellation_of_count {m : ℕ} (p : Law α) (v : α → V)
    (good : Tuple m α → Prop) [DecidablePred good]
    {X k b t C D B : ℝ} (hk : k = 2 * (m : ℝ))
    (hX : 4 ≤ X) (hC : 0 ≤ C) (hCX : 600*C ≤ X)
    (hK : exp (2*X) ≤ k) (hK' : k ≤ 2 * exp (2*X))
    (hb : 0 < b) (h : b = tanh (2*X*b))
    (ht : 1/2 ≤ t) (ht' : t ≤ b + exp (-(4*X))/4)
    (hD : 0 ≤ D) (hs : ∀ Y, good Y → ‖signedSum v Y‖ ^ 2 ≤
      Module.finrank ℝ V / (4 * π * u X k) + D)
    (hcount : GaussianCS.energy (GaussianCS.width (u X k) t)
      (atSum v good) (retained p good) ≤
      exp (Module.finrank ℝ V * countRate X k C + B)) :
    ‖mean p (fun x => mean p (fun y => phase (π * t * ‖v x - v y‖ ^ 2)))‖ ^ ((2*m)^2) ≤
      2 * lost (p.pairs m) good +
      exp (B + 2 * π * u X k * D - Module.finrank ℝ V * (exp (-(4*X))/8)) := by
  subst k
  let k := 2 * (m : ℝ)
  have hx : 0 < X := by linarith
  have hk : 0 < k := (exp_pos _).trans_le hK
  have ht0 : 0 < t := by linarith
  have hu : 0 < u X k := by unfold u; positivity
  have hq : 0 < GaussianCS.width (u X k) t := by unfold GaussianCS.width; positivity
  rw [add_comm, ← sub_le_iff_le_add]
  refine (distance_to_energy p v good hu ht0 hD hs).trans ?_
  refine (mul_le_mul_of_nonneg_left hcount (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < exp 1 * GaussianCS.width (u X k) t / t),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hgain := margin hX hC hCX hK hK' hb h ht ht'
  have hdim : 0 ≤ (Module.finrank ℝ V : ℝ) := by positivity
  dsimp only [k] at *
  linarith [mul_le_mul_of_nonneg_left hgain hdim]

#print axioms margin
#print axioms cancellation_of_count
end PackingFinite
