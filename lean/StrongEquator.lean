import StrongRotation
import StrongMomentLaw
import StrongLatitude

/-! Equatorial moments from just reflections and the dimension. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {m : ℕ} {u w : S → ℝ} {e : Fin (2*m+2) → S → ℝ}

structure Equator (μ : Measure S) (m : ℕ) (u w : S → ℝ)
    (e : Fin (2*m+2) → S → ℝ) : Prop where
  pole : Continuous u
  axis : Continuous w
  coords : ∀ i, Continuous (e i)
  range : ∀ x, u x ∈ Icc (-1 : ℝ) 1
  squares : ∀ x, ∑ i, e i x ^ 2 = 1-u x^2-w x^2
  odd : ∀ b : ℝ → ℝ, Continuous b → (∫ x, b (u x) * w x ∂μ) = 0
  reflect : ∀ b : ℝ → ℝ, Continuous b → ∀ i j (r : ℝ),
    (∫ x, b (u x) * (e i x-r*w x) * (w x+r*e i x)^(j+1) ∂μ) = 0

theorem Equator.recursion (h : Equator μ m u w e) {b : ℝ → ℝ} (hb : Continuous b)
    (j : ℕ) :
    (j+2*m+3 : ℝ) * (∫ x, b (u x) * w x^(j+2) ∂μ) =
      (j+1 : ℝ) * ∫ x, (b (u x)*(1-u x^2)) * w x^j ∂μ := by
  let f (x : S) := b (u x)
  have hf : Continuous f := hb.comp h.pole
  have hi (i : Fin (2*m+2)) :
      Integrable (fun x => f x * w x^j * e i x^2) μ :=
    int_cont ((hf.mul (h.axis.pow j)).mul ((h.coords i).pow 2))
  have hr (i : Fin (2*m+2)) := rotation_integral hf h.axis (h.coords i) j
    (h.reflect b hb i j)
  have hu := sum_congr (rfl : (Finset.univ : Finset (Fin (2*m+2))) = _) (fun i _ => hr i)
  rw [← mul_sum, ← integral_finsetSum _ (fun i _ => hi i), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hu
  have he (x : S) : (∑ i, f x*w x^j*e i x^2) =
      f x*(1-u x^2)*w x^j - f x*w x^(j+2) := by
    rw [← mul_sum, h.squares]
    ring
  have h₁ : Integrable (fun x => f x*(1-u x^2)*w x^j) μ :=
    int_cont ((hf.mul (continuous_const.sub (h.pole.pow 2))).mul (h.axis.pow j))
  have h₂ : Integrable (fun x => f x*w x^(j+2)) μ :=
    int_cont (hf.mul (h.axis.pow _))
  simp_rw [he] at hu
  rw [integral_sub h₁ h₂] at hu
  push_cast at hu
  unfold f at hu
  linarith

theorem Equator.moment_eq (h : Equator μ m u w e) (j : ℕ)
    {b : ℝ → ℝ} (hb : Continuous b) :
    moment m 0 * (∫ x, b (u x) * w x^j ∂μ) =
      moment m j * ∫ x, b (u x) * side (u x)^j ∂μ := by
  induction j using Nat.twoStepInduction generalizing b with
  | zero => simp
  | one => simp only [pow_one, h.odd b hb, moment_one, mul_zero, zero_mul]
  | more j ih _ =>
    let g (t : ℝ) := b t * (1-t^2)
    have hg : Continuous g := hb.mul (continuous_const.sub (continuous_id.pow 2))
    have hi := ih hg
    have he (x : S) : g (u x)*side (u x)^j = b (u x)*side (u x)^(j+2) := by
      unfold g
      rw [pow_add, side_sq (h.range x)]
      ring
    simp_rw [he] at hi
    have hr := h.recursion hb j
    have h₀ := moment_rec m j
    apply mul_left_cancel₀ (show (j+2*m+3 : ℝ) ≠ 0 by positivity)
    rw [mul_left_comm _ (moment m 0), hr, ← mul_assoc _ (moment m (j+2)), h₀,
      mul_left_comm (moment m 0), mul_assoc]
    exact congrArg (fun z => (j+1 : ℝ) * z) hi

end Quantitative.Code
#print axioms Quantitative.Code.Equator.recursion
#print axioms Quantitative.Code.Equator.moment_eq
