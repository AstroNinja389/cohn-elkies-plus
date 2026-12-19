import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! The angular condition in §3. Direct scalar inequalities avoid an
optimization over positive definite 2 by 2 perturbations. -/
noncomputable section
open Real
namespace Quantitative.Angle

theorem log_lower : (0.042 : ℝ) + 16/71 < log 1.30656 := by
  have hs := Real.hasSum_log_one_add (a := 0.30656) (by norm_num)
  have hh := hs.summable.sum_le_tsum (Finset.range 2) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hh
  norm_num [Finset.sum_range_succ] at hh
  linarith

private theorem tangent {h u : ℝ} (hh : 0 < h) (he : u*h = 1) :
    (1.30656 : ℝ) ≤ 1 + (1+h^2-2*(25/71)*h)/4 + (9/32)*(u-h)^2 := by
  have hi : 0 ≤ u - 2*1.114 + 1.114^2*h := by
    apply nonneg_of_mul_nonneg_left _ hh
    nlinarith only [he, sq_nonneg (1 - 1.114*h)]
  nlinarith only [hi, sq_nonneg (u - h - 0.216),
    sq_nonneg (h - (25/71 + (9/8)*0.216*(1+1.114^2)))]

variable {s h u q : ℝ}

def left (s h u : ℝ) := h+u+(1-s^2)*h/2
def right (s h : ℝ) := 2*s+(1-s^2)*h/2

theorem discriminant (hs : 1/3 ≤ s) (hs' : s ≤ 25/71)
    (hh : 0 < h) (he : u*h = 1) :
    4*(1-s^2)*1.30656 ≤ left s h u ^ 2 - right s h ^ 2 := by
  have hg : 0 < 1-s^2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (tangent hh he) (show 0 ≤ 4*(1-s^2) by positivity)
  have hc : 0 ≤ 1-4*(1-s^2)*(9/32) := by nlinarith
  refine ht.trans ?_
  have hi := mul_nonneg hc (sq_nonneg (u-h))
  have hj := mul_nonneg (sub_nonneg.mpr hs') (mul_pos hh hg).le
  unfold left right
  linear_combination hi + 2*hj - (4 + (1-s^2)) * he


theorem projected (hs : 1/3 ≤ s) (hs' : s ≤ 25/71)
    (hu : 1 ≤ u) (hq : 0 ≤ q) (hq' : q < 1) {p : ℝ} (hp : 0 < p) :
    0.042 + 16/71 <
      p*(1+u^2-2*s*u*q)/(1-s^2) - 2 -
      log (p^2*u^2*(1-q^2)/(1-s^2)) + p*(1-q)/2 := by
  let h := u⁻¹
  have hu' : 0 < u := by linarith
  have hh : 0 < h := inv_pos.mpr hu'
  have he : u*h = 1 := mul_inv_cancel₀ hu'.ne'
  let g := 1-s^2
  have hg : 0 < g := by unfold g; nlinarith
  have hq2 : 0 < 1-q^2 := by nlinarith
  let A := left s h u
  let B := right s h
  have hB : 0 < B := by
    change 0 < 2*s+g*h/2
    have : 0 < s := by linarith
    positivity
  have hl : 0 < A - B*q := by
    have h1 : 2 ≤ h+u := by
      apply le_of_mul_le_mul_left _ hu'
      nlinarith [sq_nonneg (u-1)]
    have h2 := mul_lt_of_lt_one_right hB hq'
    have h3 : A-B = h+u-2*s := by unfold A B left right; ring
    linarith
  have hsquare : 1.30656 * (4*g*(1-q^2)) ≤ (A-B*q)^2 := by
    have hd : 4*g*1.30656 ≤ A^2 - B^2 := discriminant hs hs' hh he
    linear_combination mul_le_mul_of_nonneg_right hd hq2.le + sq_nonneg (A*q-B)
  let x := p*u*(A-B*q)/(2*g)
  let det := p^2*u^2*(1-q^2)/g
  have hx : 0 < x := by unfold x; positivity
  have hd : 0 < det := by unfold det; positivity
  have hs' : 1.30656 * det ≤ x^2 := by
    unfold det x
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      _ = p^2*u^2*(1.30656*(4*g*(1-q^2))) := by field_simp; norm_num
      _ ≤ _ := by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsquare (by positivity)
  have hlog := Real.log_le_log (by positivity) hs'
  rw [log_mul (by norm_num) hd.ne', log_pow, Nat.cast_ofNat] at hlog
  have eq : p*(1+u^2-2*s*u*q)/(1-s^2) + p*(1-q)/2 = 2*x := by
    have hn : 1 - s^2 ≠ 0 := hg.ne'
    unfold x A B left right g h
    field_simp
    ring
  change _ < _ - 2 - log det + _
  linarith only [log_lower, hlog, log_le_sub_one_of_pos hx, eq]


/-- The angular test using only the two diagonal entries and the
off-diagonal entry of the projected Gram matrix, after normalization. -/
theorem angular {p v b T : ℝ} (hs : 1/3 ≤ s) (hs' : s ≤ 25/71)
    (ht : 71/64 ≤ T) (hp : 0 < p) (hv : p ≤ v) (hd : b^2 < p*v)
    (hcost : (p+v+2*s*b)/(1-s^2) - 2 - log ((p*v-b^2)/(1-s^2)) < 0.042) :
    1/2 < T*p*(1-|b|/√(p*v)) := by
  let u := √(v/p)
  have hv' := hp.trans_le hv
  have hu : 1 ≤ u := by
    exact Real.one_le_sqrt.mpr (by rw [le_div_iff₀ hp, one_mul]; exact hv)
  have hu' : 0 < u := by linarith
  have hu2 : p*u^2 = v := by
    unfold u
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hp.ne']
  have hroot : √(p*v) = p*u := by
    rw [← hu2, ← mul_assoc, ← sq, ← mul_pow, sqrt_sq (by positivity)]
  let q := |b| / √(p*v)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).mpr
    (Real.lt_sqrt_of_sq_lt (by rwa [sq_abs]))
  have hqeq : p*u*q = |b| := by
    unfold q
    rw [hroot, mul_div_cancel₀ _ (by positivity)]
  have he : p^2*u^2*(1-q^2) = p*v-b^2 := by
    rw [mul_sub, mul_one, ← mul_pow, ← mul_pow, hqeq, sq_abs]
    rw [← hu2]
    ring
  have ht' : p*(1+u^2-2*s*u*q)/(1-s^2) ≤ (p+v+2*s*b)/(1-s^2) := by
    apply div_le_div_of_nonneg_right _ (by nlinarith)
    have hss : 0 < s := by linarith
    have hab := mul_le_mul_of_nonneg_left (neg_abs_le b) hss.le
    rw [← hqeq] at hab
    linarith
  have h := projected hs hs' hu hq hq' hp
  rw [he] at h
  have hgap : 16/71 < p*(1-q)/2 := by linarith only [h, ht', hcost]
  change 1/2 < T*p*(1-q)
  rw [mul_assoc]
  nlinarith only [hgap, mul_le_mul_of_nonneg_right ht (show 0 ≤ p*(1-q) by linarith)]

#print axioms angular
#print axioms projected
#print axioms log_lower
#print axioms discriminant
end Quantitative.Angle
