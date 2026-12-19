import StrongZonalDimension
import StrongZonalDegree
import StrongKLLine

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

theorem ratio_entropy (hn : 4 ≤ n) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : (k:ℝ) ≤ n*u+1) :
    ratio n k ≤ (1+u)/u*exp (n*Angle.KL u) := by
  refine ((ratio_le hn k).trans (choose_bound hu n k)).trans ?_
  have h₀ : 0 < 1+u := by positivity
  have hh := log_le_log hu (show u ≤ 1+u by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity)
    (exp_pos _).ne',log_div h₀.ne' hu.ne',log_exp,Angle.KL]
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hh)]

theorem factor_exists {a r : ℝ} (ha : a < 2*r) :
    ∃ m : ℕ, a < factor m*r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*r/(2*r-a))
  rw [div_lt_iff₀ (by linarith)] at hm
  refine ⟨m,?_⟩
  rw [factor,sub_mul,lt_sub_iff_add_lt,div_mul_eq_mul_div,← lt_sub_iff_add_lt',
    div_lt_iff₀ (by positivity)]
  linarith

theorem finite_entropy {t A : ℝ} (ht : 0 < t) (hu : t < 1) (ha : 0 ≤ A) (m : ℕ)
    (hh : A < factor m*slopeParam t)
    {I : Type} [Fintype I] (v : I → Vec n) (hn : 4 ≤ n)
    (hv : ∀ i, len (v i) = 1) (hsep : ∀ i j, i ≠ j → prod (v i) (v j) ≤ A) :
    (Fintype.card I:ℝ) ≤ total m (slopeParam t)^2/(factor m*slopeParam t-A)*
      ((1+degreeParam t)/degreeParam t)*exp (n*Angle.KL (degreeParam t)) := by
  have hp := degree_pos ht hu
  have he := finite_code v hn hv ha hsep _ m (slope_pos ht) (slope_le hn ht hu) hh
  have hd := sub_pos.mpr hh
  rw [mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left (ratio_entropy hn hp ?_) (by positivity))
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

end Quantitative.Zonal
#print axioms Quantitative.Zonal.finite_entropy
