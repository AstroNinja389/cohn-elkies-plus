import StrongZonalFinite

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

theorem choose_rec (n k : ℕ) :
    ((n+(k+1)).choose (k+1):ℝ) = (n+k).choose k*((n:ℝ)+k+1)/(k+1) := by
  rw [eq_div_iff (by positivity)]
  have he : (n+(k+1)).choose (k+1)*(k+1) = (n+k).choose k*(n+k+1) := by
    rw [← Nat.add_assoc,Nat.choose_succ_succ,add_mul,Nat.choose_succ_right_eq]
    rw [show n+k-k = n by omega]
    ring
  exact_mod_cast he

theorem ratio_step (hn : 4 ≤ n) (k : ℕ) :
    ratio n (k+1) = ratio n k*(den n k*gap n (k+1)/(gap n k*(k+1))) := by
  rw [ratio,ratio,weight,baseMass,b_succ,α]
  field_simp [(den_pos hn k).ne',(gap_pos hn k).ne',(gap_pos hn (k+1)).ne',
    (base_pos hn k).ne']

theorem ratio_le (hn : 4 ≤ n) (k : ℕ) :
    ratio n k ≤ (n+k).choose k := by
  induction k with
  | zero => simp [ratio,weight,baseMass]
  | succ k ih =>
    rw [ratio_step hn,choose_rec,mul_div_assoc ((n+k).choose k : ℝ)]
    have ha := gap_pos hn k
    have hb := gap_pos hn (k+1)
    have hc := den_pos hn k
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc ((n:ℝ)+k+1)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold gap den
    push_cast
    linarith [show (4:ℝ) ≤ n by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) k]

theorem choose_bound {u : ℝ} (hu : 0 < u) (n k : ℕ) :
    ((n+k).choose k:ℝ) ≤ (1+u)^(n+k)/u^k := by
  rw [le_div_iff₀ (by positivity),mul_comm,add_comm (1:ℝ),add_pow]
  simpa only [one_pow,mul_one] using single_le_sum
    (f := fun i => u^i*1^(n+k-i)*((n+k).choose i:ℝ)) (fun _ _ => by positivity)
    (mem_range.mpr (by omega : k < n+k+1))

end Quantitative.Zonal
#print axioms Quantitative.Zonal.ratio_le
#print axioms Quantitative.Zonal.choose_bound
