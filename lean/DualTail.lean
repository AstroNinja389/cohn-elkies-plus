import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Real estimates at the end of the saddle argument in §1. On the real contour
`u s` is the continuous extension of `tanh (π*s/4) / (π*s/4)`.
The contour bound and the positive lower estimates at the saddle are inputs.
-/
noncomputable section
open Real Set MeasureTheory Filter
namespace GaussianPacking.DualTail

def g (v : ℝ) : ℝ := log v - v + 1

def u (s : ℝ) : ℝ :=
  if s = 0 then 1 else tanh (π * |s| / 4) / (π * |s| / 4)

theorem u_eq {s : ℝ} (hs : s ≠ 0) : u s = tanh (π*s/4) / (π*s/4) := by
  rw [u, ite_eq_right hs]
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, neg_div, tanh_neg, neg_div_neg_eq]

private lemma tanh_deriv (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  convert h using 1
  · ext y
    exact Real.tanh_eq_sinh_div_cosh y
  · have hc := (cosh_pos x).ne'
    field_simp

private lemma tanh_le_id {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have hm : Monotone (fun t => t - tanh t) :=
    monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_id' t).sub (tanh_deriv t))
      (fun t => by dsimp; linarith [sq_nonneg (tanh t)])
  simpa using hm hx

/-- A global rational lower bound, also controlling the reciprocal for large arguments. -/
lemma tanh_rational {x : ℝ} (hx : 0 ≤ x) : x / (1+x) ≤ tanh x := by
  rw [Real.tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (exp_pos (-x)).le
  rw [← exp_add, show 2*x + -x = x by ring] at h
  linarith

theorem tanh_cubic {x : ℝ} (hx : 0 ≤ x) : x - x^3 / 3 ≤ tanh x := by
  have hd (t : ℝ) : HasDerivAt (fun z => tanh z - z + z^3 / 3)
      (t^2 - tanh t ^ 2) t := by
    convert ((tanh_deriv t).sub (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 3).div_const 3) using 1
    norm_num
    ring
  have hm : MonotoneOn (fun z => tanh z - z + z^3 / 3) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have hp : 0 ≤ tanh t := le_trans (by positivity) (tanh_rational ht')
    exact sub_nonneg.mpr (pow_le_pow_left₀ hp (tanh_le_id ht') 2)
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h
  linarith

theorem u_bounds (s : ℝ) :
    1 / (1 + |s|) ≤ u s ∧ u s ≤ 1 ∧ 1 - u s ≤ π^2 / 48 * s^2 := by
  by_cases hs : s = 0
  · subst s
    simp [u]
  have ha := abs_pos.mpr hs
  let x := π * |s| / 4
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ |s| := by
    unfold x
    linarith [mul_le_mul_of_nonneg_right pi_lt_four.le ha.le]
  rw [u, ite_eq_right hs]
  change 1 / (1 + |s|) ≤ tanh x / x ∧ tanh x / x ≤ 1 ∧
    1 - tanh x / x ≤ π^2 / 48 * s^2
  refine ⟨?_, (div_le_one hx).mpr (tanh_le_id hx.le), ?_⟩
  · refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < 1+x)
      (add_le_add_right hx' _)) ?_
    rw [le_div_iff₀ hx, div_mul_eq_mul_div, one_mul]
    exact tanh_rational hx.le
  · have hq : x^2 / 3 = π^2 / 48 * s^2 := by
      unfold x
      rw [div_pow, mul_pow, sq_abs]
      ring
    rw [← hq, sub_le_comm, le_div_iff₀ hx]
    linarith [tanh_cubic hx.le]

/-- Global tangent at `X₀ = 1+θ`, valid even when `X*u s` is to its left. -/
theorem tangent {θ X : ℝ} (hθ : 0 ≤ θ) (hX : 0 < X) (s ε M : ℝ) :
    M + g (X * u s) - ε * s^2 ≤
      M + g (1+θ) - (ε - θ * π^2 / 48) * s^2 - θ * (X-(1+θ)) * u s / (1+θ) := by
  obtain ⟨hu, _, hq⟩ := u_bounds s
  have hu' : 0 < u s := lt_of_lt_of_le (by positivity) hu
  have hx : 0 < 1+θ := by positivity
  have ht := log_le_sub_one_of_pos (show 0 < X * u s / (1+θ) by positivity)
  rw [log_div (by positivity) hx.ne'] at ht
  unfold g
  have he : X * u s / (1+θ) - 1 - X * u s + (1+θ) =
      θ * (1-u s) - θ * (X-(1+θ)) * u s / (1+θ) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left hq hθ]

#print axioms u_eq
#print axioms tanh_rational
#print axioms tanh_cubic
#print axioms u_bounds
#print axioms tangent


/-- The total absolute mass past `A` is a single bound for *every* terminal
interval. Strict positivity on `(0,A]` also treats primitives ending before `A`. -/
theorem primitive_pos_of_mass {f : ℝ → ℝ} {A : ℝ}
    (hf : Continuous f) (hpos : ∀ t ∈ Ioc 0 A, 0 < f t)
    (hint : IntegrableOn (fun t => |f t|) (Ioi A))
    (hmass : (∫ t in Ioi A, |f t|) < ∫ t in (0:ℝ)..A, f t)
    {T : ℝ} (hT : 0 < T) : 0 < ∫ t in (0:ℝ)..T, f t := by
  rcases le_or_gt T A with ht | ht
  · exact intervalIntegral.integral_pos hT hf.continuousOn
      (fun t h => (hpos t ⟨h.1, h.2.trans ht⟩).le)
      ⟨T, ⟨hT.le, le_rfl⟩, hpos T ⟨hT, ht⟩⟩
  have htail : |∫ t in A..T, f t| ≤ ∫ t in Ioi A, |f t| := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht.le).trans ?_
    rw [intervalIntegral.integral_of_le ht.le]
    exact setIntegral_mono_set hint (Eventually.of_forall fun t => abs_nonneg _)
      (show Ioc A T ⊆ Ioi A from fun _ h => h.1).eventuallySubset
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 A) (hf.intervalIntegrable A T)]
  linarith [neg_le_abs (∫ t in A..T, f t)]

/-- The hypothesis in the radius coordinate `t`, with the exact weight of (dual). -/
theorem weighted_primitive_pos {n : ℕ} {F : ℝ → ℝ} {A : ℝ}
    (hF : Continuous F) (hpos : ∀ t ∈ Ioc 0 A, 0 < F t)
    (hint : IntegrableOn (fun t => |t^n * F t|) (Ioi A))
    (hmass : (∫ t in Ioi A, |t^n * F t|) < ∫ t in (0:ℝ)..A, t^n * F t)
    {T : ℝ} (hT : 0 < T) : 0 < ∫ t in (0:ℝ)..T, t^n * F t :=
  primitive_pos_of_mass ((continuous_id.pow n).mul hF)
    (fun t ht => mul_pos (pow_pos ht.1 n) (hpos t ht)) hint hmass hT

#print axioms primitive_pos_of_mass
#print axioms weighted_primitive_pos


def delta (ε θ : ℝ) : ℝ := ε - θ * π^2 / 48

theorem small_perturbation {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    0 < 2*(ε+ε^2) ∧ 2*(ε+ε^2) ≤ 1 ∧ 0 < delta ε (2*(ε+ε^2)) := by
  have hθ : 2*(ε+ε^2) ≤ 5/2 * ε := by nlinarith
  refine ⟨by positivity, by linarith, ?_⟩
  unfold delta
  have hπ : π^2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
  linarith [mul_le_mul_of_nonneg_left hπ (show 0 ≤ 2*(ε+ε^2) by positivity)]

private lemma exp_decay {θ X : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hX : 1+θ ≤ X) (s : ℝ) :
    exp (-(θ * (X-(1+θ)) * u s / (1+θ))) ≤ (1+θ) / θ / X * (1 + |s|) := by
  obtain ⟨hu, hu', _⟩ := u_bounds s
  have hp : 0 < X := by linarith
  have hp' : 0 < u s := lt_of_lt_of_le (by positivity) hu
  have ht : θ * u s ≤ 1 := by nlinarith
  have he : θ * X / (1+θ) / (1+|s|) ≤ exp (θ * (X-(1+θ)) * u s / (1+θ)) := by
    calc
      _ = θ * X / (1+θ) * (1 / (1+|s|)) := by ring
      _ ≤ θ * X / (1+θ) * u s := by gcongr
      _ = θ * (X-(1+θ)) * u s / (1+θ) + θ * u s := by field_simp; ring
      _ ≤ _ := (add_le_add_right ht _).trans (add_one_le_exp _)
  rw [exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by positivity) he).trans_eq ?_
  field_simp

/-- A pointwise integrable majorant. Using one power of `1/X` suffices,
because integration in the radius uses `X=(t/R)^2`. -/
theorem exp_tangent {θ X ε l : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hX : 1+θ ≤ X) (hd : 0 < delta ε θ) (hl : 1 ≤ l) (M s : ℝ) :
    exp (l * (M + g (X * u s) - ε * s^2)) ≤
      exp (l * (M + g (1+θ))) * ((1+θ) / θ) / X * ((1+|s|) * exp (-delta ε θ * s^2)) := by
  have hp : 0 < X := by linarith
  have hu : 0 < u s := lt_of_lt_of_le (by positivity) (u_bounds s).1
  let y := θ * (X-(1+θ)) * u s / (1+θ)
  have hy : 0 ≤ y := by
    have := sub_nonneg.mpr hX
    unfold y
    positivity
  calc
    _ ≤ exp (l * (M + g (1+θ)) + (-delta ε θ * s^2) + -y) := by
      apply exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left (tangent hθ.le hp s ε M) (by linarith : 0 ≤ l)
      change l * _ ≤ l * (M + g (1+θ) - delta ε θ * s^2 - y) at ht
      linarith [mul_nonneg (sub_nonneg.mpr hl)
        (show 0 ≤ delta ε θ * s^2 + y by positivity)]
    _ = exp (l * (M + g (1+θ))) * exp (-delta ε θ * s^2) * exp (-y) := by
      rw [exp_add, exp_add]
    _ ≤ exp (l * (M + g (1+θ))) * exp (-delta ε θ * s^2) *
          ((1+θ)/θ/X * (1+|s|)) :=
      mul_le_mul_of_nonneg_left (exp_decay hθ hθ' hX s) (by positivity)
    _ = _ := by ring

#print axioms small_perturbation
#print axioms exp_tangent


/-- The constant depends only on the perturbation parameters, not on dimension. -/
def tailConst (ε θ : ℝ) : ℝ :=
  ((1+θ)/θ) * ∫ s : ℝ, (1+|s|) * exp (-delta ε θ * s^2)

def contour (ε M l X : ℝ) : ℝ :=
  ∫ s : ℝ, exp (l * (M + g (X * u s) - ε * s^2))

theorem contour_le {θ X ε l : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hX : 1+θ ≤ X) (hd : 0 < delta ε θ) (hl : 1 ≤ l) (M : ℝ) :
    contour ε M l X ≤ exp (l * (M + g (1+θ))) * tailConst ε θ / X := by
  have hi : Integrable (fun s : ℝ => (1+|s|) * exp (-delta ε θ * s^2)) := by
    simpa only [Pi.add_apply, add_mul, one_mul, abs_mul, abs_of_pos (exp_pos _)] using!
      (integrable_exp_neg_mul_sq hd).add (integrable_mul_exp_neg_mul_sq hd).abs
  unfold contour tailConst
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le)
    (hi.const_mul (exp (l * (M + g (1+θ))) * ((1+θ) / θ) / X))
    (Eventually.of_forall (exp_tangent hθ hθ' hX hd hl M))).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- Direct comparison on the open tail gives both integrability and its total mass. -/
theorem tail_mass {f : ℝ → ℝ} {B A : ℝ} (hf : Continuous f) (hA : 0 < A)
    (h : ∀ t ∈ Ioi A, |f t| ≤ B / t^2) :
    IntegrableOn (fun t => |f t|) (Ioi A) ∧ (∫ t in Ioi A, |f t|) ≤ B / A := by
  have hi : Integrable (fun t : ℝ => B * t ^ (-2 : ℝ)) (volume.restrict (Ioi A)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) hA) B
  have he : (fun t => |f t|) ≤ᵐ[volume.restrict (Ioi A)] (fun t : ℝ => B * t ^ (-2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    simpa only [rpow_neg_ofNat, zpow_neg, zpow_ofNat, div_eq_mul_inv] using h t ht
  have hint := hi.mono_nonneg hf.abs.aestronglyMeasurable
    (Eventually.of_forall fun t => abs_nonneg _) he
  refine ⟨hint, (integral_mono_ae hint hi he).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hA]
  norm_num [div_eq_mul_inv, Real.rpow_neg_one]

#print axioms contour_le
#print axioms tail_mass


private lemma lower_interval {f : ℝ → ℝ} {a b A D : ℝ}
    (hf : Continuous f) (hpos : ∀ t ∈ Ioc 0 A, 0 < f t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A)
    (hl : ∀ t ∈ Icc a b, D ≤ f t) : (b-a)*D ≤ ∫ t in (0:ℝ)..A, f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 A)] f :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => (hpos t ht).le)
  calc
    _ = ∫ _ in a..b, D := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ t in a..b, f t := intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hl
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb hn (hf.intervalIntegrable _ _)

/-- The total mass of the normalized tail in radius coordinates. -/
theorem contour_tail_mass {f : ℝ → ℝ} {θ ε l R M : ℝ} (hf : Continuous f)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < delta ε θ) (hl : 1 ≤ l) (hR : 0 < R)
    (hc : ∀ t ∈ Ioi (R * √(1+θ)), |f t| ≤ contour ε M l ((t/R)^2)) :
    IntegrableOn (fun t => |f t|) (Ioi (R * √(1+θ))) ∧
    (∫ t in Ioi (R * √(1+θ)), |f t|) ≤
      exp (l * (M + g (1+θ))) * tailConst ε θ * R^2 / (R * √(1+θ)) := by
  apply tail_mass hf (by positivity)
  intro t ht
  have hx : 1+θ ≤ (t/R)^2 := by
    have hs : √(1+θ) ≤ t / R := (le_div_iff₀ hR).mpr (by rw [mul_comm]; exact ht.le)
    exact (Real.sq_sqrt (by positivity : 0 ≤ 1+θ)).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) hs 2)
  refine ((hc t ht).trans (contour_le hθ hθ' hx hd hl M)).trans_eq ?_
  rw [div_pow, div_div_eq_mul_div]

/-- In the paper take `l=n/2`, `C=(√(2*exp 1/π)/R)^n`, and `M=-ε+2*ε^2`.
The fixed left interval is parametrized by the normalized radius `t/R`.
The assumptions `hpos`, `hleft` and `hc` are the analytic inputs. -/
theorem dual_primitive {n : ℕ} {F : ℝ → ℝ} {θ ε l R C M η a b : ℝ}
    (hF : Continuous F) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < delta ε θ)
    (hl : 1 ≤ l) (hR : 0 < R) (hC : 0 < C)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ √(1+θ))
    (hpos : ∀ t ∈ Ioc 0 (R * √(1+θ)), 0 < F t)
    (hleft : ∀ t ∈ Icc (R*a) (R*b),
      exp (l * (M + g (1+θ) + η)) ≤ C * (t^n * F t))
    (hc : ∀ t ∈ Ioi (R * √(1+θ)), |C * (t^n * F t)| ≤ contour ε M l ((t/R)^2))
    (hgap : tailConst ε θ < (b-a) * exp (l*η))
    {T : ℝ} (hT : 0 < T) : 0 < ∫ t in (0:ℝ)..T, t^n * F t := by
  let f := fun t => C * (t^n * F t)
  have hf : Continuous f := continuous_const.mul ((continuous_id.pow n).mul hF)
  have hp : ∀ t ∈ Ioc 0 (R * √(1+θ)), 0 < f t :=
    fun t ht => mul_pos hC (mul_pos (pow_pos ht.1 n) (hpos t ht))
  obtain ⟨hint, hmass⟩ := contour_tail_mass hf hθ hθ' hd hl hR hc
  have hlow := lower_interval hf hp (mul_pos hR ha).le
    (mul_le_mul_of_nonneg_left hab.le hR.le) (mul_le_mul_of_nonneg_left hb hR.le) hleft
  have hcomp : (∫ t in Ioi (R * √(1+θ)), |f t|) < ∫ t in (0:ℝ)..R * √(1+θ), f t := by
    refine hmass.trans_lt (lt_of_lt_of_le ?_ hlow)
    rw [div_lt_iff₀ (by positivity), mul_add l _ η, exp_add]
    have hs : 1 ≤ √(1+θ) := by
      exact Real.one_le_sqrt.mpr (by linarith)
    have hgap' := hgap.trans_le (le_mul_of_one_le_right
      (mul_nonneg (sub_nonneg.mpr hab.le) (exp_pos _).le) hs)
    convert mul_lt_mul_of_pos_left hgap'
      (show 0 < exp (l * (M + g (1+θ))) * R^2 by positivity) using 1 <;> ring
  have h := primitive_pos_of_mass hf hp hint hcomp hT
  unfold f at h
  rw [intervalIntegral.integral_const_mul] at h
  exact pos_of_mul_pos_right h hC.le

#print axioms contour_tail_mass
#print axioms dual_primitive


/-- The paper's `U`, evaluated at `X=(t/R)^2`. -/
def normalized (n : ℕ) (R : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * exp 1 * (t/R)^2 / π) ^ ((n:ℝ)/2) * F t

theorem normalized_eq (n : ℕ) (F : ℝ → ℝ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    normalized n R F t = (√(2 * exp 1 / π) / R)^n * (t^n * F t) := by
  unfold normalized
  rw [show 2 * exp 1 * (t/R)^2 / π = 2 * exp 1 / π * (t/R)^2 by ring,
    show (n:ℝ)/2 = (1/2:ℝ) * n by ring, Real.rpow_mul_natCast (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    ← mul_assoc, ← mul_pow]
  ring

/-- For all large dimensions, uniformly in the scale and the terminal radius,
the two saddle estimates and the real-contour comparison imply (dual)'s
primitive inequality. The length and exponential gain are fixed in advance. -/
theorem eventually_dual_primitive {θ ε η a b : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1/4) (hθ : θ = 2 * (ε + ε^2)) (hη : 0 < η)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ √(1+θ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (R M : ℝ) (F : ℝ → ℝ), 0 < R → Continuous F →
      (∀ t ∈ Ioc 0 (R * √(1+θ)), 0 < F t) →
      (∀ t ∈ Icc (R*a) (R*b),
        exp ((n:ℝ)/2 * (M + g (1+θ) + η)) ≤ normalized n R F t) →
      (∀ t ∈ Ioi (R * √(1+θ)),
        |normalized n R F t| ≤ contour ε M ((n:ℝ)/2) ((t/R)^2)) →
      ∀ T : ℝ, 0 < T → 0 < ∫ t in (0:ℝ)..T, t^n * F t := by
  obtain ⟨ht, ht', hd⟩ : 0 < θ ∧ θ ≤ 1 ∧ 0 < delta ε θ := by
    rw [hθ]
    exact small_perturbation hε he
  have hn : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (b-a) * exp ((n:ℝ)/2 * η)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hn.atTop_mul_const hη)).const_mul_atTop (sub_pos.mpr hab)
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_gt_atTop (tailConst ε θ))] with n hn' hgap
  intro R M F hR hF hp hleft hc T hT
  refine dual_primitive (n := n) (M := M) (C := (√(2 * exp 1 / π) / R)^n)
    hF ht ht' hd hn' hR (by positivity) ha hab hb hp ?_ ?_ hgap hT
  · intro t h
    rw [← normalized_eq n F hR (lt_of_lt_of_le (mul_pos hR ha) h.1)]
    exact hleft t h
  · intro t h
    rw [← normalized_eq n F hR (lt_trans (by positivity : 0 < R * √(1+θ)) h)]
    exact hc t h

#print axioms normalized_eq
#print axioms eventually_dual_primitive


/-- A negative left derivative gives a fixed closed interval of normalized
radii where the limiting exponent exceeds its endpoint value by `2*η`. -/
theorem left_interval {J : ℝ → ℝ} {X d : ℝ} (hX : 0 < X) (hd : d < 0)
    (hJ : HasDerivWithinAt J d (Iic X) X) :
    ∃ a b η : ℝ, 0 < a ∧ a < b ∧ b < √X ∧ 0 < η ∧
      ∀ r ∈ Icc a b, J X + 2*η ≤ J (r^2) := by
  have hh := (hJ.mono Iio_subset_Iic_self).limsup_slope_le' (by simp)
    (show d < d/2 by linarith)
  obtain ⟨z, hz, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨a, ha, haX⟩ := exists_between (max_lt (show z < X from hz) hX)
  obtain ⟨b, hab, hbX⟩ := exists_between haX
  obtain ⟨hza, ha0⟩ := max_lt_iff.mp ha
  have hb0 := ha0.trans hab
  refine ⟨√a, √b, -d*(X-b)/4, sqrt_pos.mpr ha0, sqrt_lt_sqrt ha0.le hab,
    sqrt_lt_sqrt hb0.le hbX, div_pos (mul_pos (neg_pos.mpr hd)
      (sub_pos.mpr hbX)) (by norm_num), ?_⟩
  intro r hr
  have hr0 := (sqrt_nonneg a).trans hr.1
  have hra : a ≤ r^2 := (sq_sqrt ha0.le).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg a) hr.1 2)
  have hrb : r^2 ≤ b := (pow_le_pow_left₀ hr0 hr.2 2).trans (sq_sqrt hb0.le).le
  have hlt := hrb.trans_lt hbX
  have h : slope J X (r^2) < d/2 := hs ⟨hza.trans_le hra, hlt⟩
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hlt)] at h
  linarith [mul_nonpos_of_nonpos_of_nonneg hd.le (sub_nonneg.mpr hrb)]

/-- The final step of §1 assuming the real contour comparison and the saddle
asymptotic. Only the lower half of uniform convergence on compact interior
intervals is used. `J` is the limiting exponent in the squared radius. -/
theorem dual_of_saddle {ε θ M : ℝ} {J : ℝ → ℝ} {R : ℕ → ℝ} {F : ℕ → ℝ → ℝ}
    (hε : 0 < ε) (he : ε ≤ 1/4) (hθ : θ = 2 * (ε + ε^2))
    (hend : J (1+θ) = M + g (1+θ))
    (hderiv : HasDerivWithinAt J (1/(1+θ)-1) (Iic (1+θ)) (1+θ))
    (hinit : ∀ᶠ n : ℕ in atTop, 0 < R n ∧ Continuous (F n) ∧
      ∀ t ∈ Ioc 0 (R n * √(1+θ)), 0 < F n t)
    (hsaddle : ∀ a b η : ℝ, 0 < a → a < b → b < √(1+θ) → 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (R n*a) (R n*b),
        J ((t/R n)^2) - η ≤ log (normalized n (R n) (F n) t) / ((n:ℝ)/2))
    (hcontour : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioi (R n * √(1+θ)),
      |normalized n (R n) (F n) t| ≤ contour ε M ((n:ℝ)/2) ((t/R n)^2)) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T → 0 < ∫ t in (0:ℝ)..T, t^n * F n t := by
  have ht : 0 < θ := by rw [hθ]; positivity
  have hd : 1/(1+θ)-1 < 0 := by
    rw [sub_neg, div_lt_one (by positivity)]
    linarith
  obtain ⟨a, b, η, ha, hab, hb, hη, hleft⟩ :=
    left_interval (by positivity) hd hderiv
  filter_upwards [hinit, hsaddle a b η ha hab hb hη, hcontour,
    eventually_dual_primitive hε he hθ hη ha hab hb.le, eventually_gt_atTop 0]
    with n hi hs hc hp hn
  obtain ⟨hR, hF, hpos⟩ := hi
  refine hp (R n) M (F n) hR hF hpos ?_ hc
  intro t ht'
  have hr : t/R n ∈ Icc a b :=
    ⟨(le_div_iff₀ hR).mpr (by rw [mul_comm]; exact ht'.1),
     (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact ht'.2)⟩
  have ht0 := (mul_pos hR ha).trans_le ht'.1
  have htF := hpos t ⟨ht0, ht'.2.trans (mul_le_mul_of_nonneg_left hb.le hR.le)⟩
  have hu : 0 < normalized n (R n) (F n) t := by
    rw [normalized_eq n (F n) hR ht0]
    positivity
  have hl := hleft _ hr
  rw [hend] at hl
  rw [← Real.le_log_iff_exp_le hu, mul_comm, ← le_div_iff₀ (by positivity : 0 < (n:ℝ)/2)]
  exact le_trans (by linarith) (hs t ht')

#print axioms left_interval
#print axioms dual_of_saddle

end GaussianPacking.DualTail
