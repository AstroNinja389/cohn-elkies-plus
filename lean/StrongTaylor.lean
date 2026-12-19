import StrongProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Real
namespace Quantitative.Angle

theorem exp_remainder {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ (1+z)*exp (-z) + z^2/2 := by
  let f (x : ℝ) := (1+x)*exp (-x) + x^2/2
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x*(1-exp (-x)))
      (convex_Ici _) (by unfold f; fun_prop) ?_ ?_
    · intro x _
      have h := (((hasDerivAt_id' x).const_add 1).mul (hasDerivAt_id' x).neg.exp).add
        (((hasDerivAt_id' x).pow 2).div_const 2)
      convert h.hasDerivWithinAt using 1
      simp only [Pi.neg_apply]
      push_cast
      ring
    · intro x hx
      have h : 0 ≤ x := interior_subset hx
      exact mul_nonneg h (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)))
  simpa [f] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz

theorem entropy_lower {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    (1-p)^2/2 + (1-p)^3/3 ≤ entropy p := by
  have hn := sub_nonneg.mpr hu
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |1-p| < 1 by rw [abs_of_nonneg hn]; linarith)
  have hh := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [hs.tsum_eq, sub_sub_cancel] at hh
  norm_num [Finset.sum_range_succ] at hh
  unfold entropy
  linarith

private theorem numeric {x b : ℝ} (hx : 0 ≤ x) (hu : x ≤ 16)
    (h : ((∑ m ∈ Finset.range 7, (-x/16)^m / (m.factorial : ℝ)) +
        (x/16)^7 * (1/4410))^16 ≤ b) : exp (-x) ≤ b := by
  have h₀ : |(-x/16)| = x/16 := by rw [abs_div, abs_neg, abs_of_nonneg hx]; norm_num
  have hh := (abs_le.mp (Real.exp_bound (x := -x/16)
    (show |-x/16| ≤ 1 by rw [h₀]; linarith) (n := 7) (by decide))).2
  rw [h₀] at hh
  have he := sub_le_iff_le_add'.mp hh
  have hp := pow_le_pow_left₀ (exp_pos _).le he 16
  rw [← Real.exp_natCast_mul, show ((16 : ℕ) : ℝ) * (-x/16) = -x by push_cast; ring] at hp
  norm_num [Nat.factorial] at hp
  exact hp.trans h

theorem exp_low : exp (-6.47875) ≤ 0.00155 := by
  apply numeric (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_middle : exp (-6.9225) ≤ 0.00099 := by
  apply numeric (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_upper : exp (-8.165) ≤ 0.000285 := by
  apply numeric (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_endpoint : exp (-8.875) ≤ 0.00014 := by
  apply numeric (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]


/-- The diagonal entry alone controls the entropy loss. -/
theorem one_diagonal {p v b s : ℝ} (hs : 1/3 ≤ s) (hs' : s ≤ 25/71)
    (hp : 0 < p) (hd : b^2 < p*v) :
    entropy p ≤ (p+v+2*s*b)/(1-s^2) - 2 - log ((p*v-b^2)/(1-s^2)) := by
  let g := 1-s^2
  have hg : 0 < g := by unfold g; nlinarith
  let w := (p*v-b^2)/(p*g)
  have hw : 0 < w := div_pos (sub_pos.mpr hd) (mul_pos hp hg)
  have he : (p*v-b^2)/(1-s^2) = p*w := by
    change (p*v-b^2)/g = _
    unfold w
    field_simp
  have ht : (p+v+2*s*b)/(1-s^2) = p + w + (b+s*p)^2/(p*g) := by
    change (p+v+2*s*b)/g = _
    unfold w
    field_simp
    unfold g
    ring
  rw [ht, he, log_mul hp.ne' hw.ne']
  unfold entropy
  linarith only [log_le_sub_one_of_pos hw,
    (by positivity : 0 ≤ (b+s*p)^2/(p*g))]

#print axioms one_diagonal
#print axioms exp_remainder
#print axioms entropy_lower
#print axioms exp_endpoint
end Quantitative.Angle
