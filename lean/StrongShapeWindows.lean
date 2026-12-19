import StrongBothTails

noncomputable section
open Real Filter Quantitative.Central
namespace Quantitative.Tail

def start (d : ℕ) (X : ℝ) := √(d*X)/π

theorem start_pos {d : ℕ} (hd : 0 < d) {X : ℝ} (hx : 0 < X) : 0 < start d X := by
  unfold start; positivity

theorem start_large {X : ℝ} (hx : 0 < X) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ start d X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (π^2/X))] with d hd
  rw [start,le_div_iff₀ pi_pos,one_mul,le_sqrt pi_pos.le (by positivity)]
  exact (div_le_iff₀ hx).mp hd

theorem shape_start {d : ℕ} (hd : 0 < d) {X : ℝ} (hx : 0 ≤ X) :
    shape d (start d X) = X := by
  rw [shape,start,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem shape_mul (d : ℕ) (r t : ℝ) :
    shape d (r*t) = shape d r*t^2 := by
  unfold shape
  ring

theorem shape_mono {d : ℕ} {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    shape d r ≤ shape d t := by unfold shape; gcongr

theorem shape_strict {d : ℕ} (hd : 0 < d) {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) :
    shape d r < shape d t := by unfold shape; gcongr

/-- Only lower estimates in the saddle regions are required here. -/
structure PositiveWindows (P : ℂ → ℂ) (d : ℕ) (δ a b c K : ℝ) : Prop where
  main : ∀ r : ℝ, 0 < r → shape d r < a → 0 ≤ radial (family P) d 1 (r^2)
  test : ∀ r : ℝ, 0 ≤ r → shape d r < 1+4*δ →
    0 ≤ radial (family (Central.test δ)) d 1 (r^2)
  first : ∀ r : ℝ, 0 < r → a ≤ shape d r → shape d r < c →
    floor d (-5e-10) ≤ profile (family (Central.test δ)) d r
  peak : ∀ r : ℝ, 0 < r → b ≤ shape d r → shape d r < c →
    floor d K ≤ profile (family (Central.test δ)) d r

theorem window_ratio {b c : ℝ} (hb : 0 < b) (hu : b < c) :
    ∃ q : ℝ, 1 < q ∧ b*q^2 = c := by
  have hh : 1 < (c)/b := (one_lt_div hb).mpr hu
  refine ⟨√((c)/b),?_,?_⟩
  · rw [lt_sqrt (by norm_num)]
    simpa using hh
  rw [sq_sqrt (by linarith),mul_div_cancel₀ _ hb.ne']

/-- The lower bound is needed only on an interval strictly inside the
positive range. A fixed number of geometric steps suffices to cover
the gap to the start of the negative tail. -/
theorem shifted_index {c q T X : ℝ} {i L : ℕ} (hl : T ≤ c*(q^L)^2) (hx : c*(q^i)^2 ≤ X) (ht : T ≤ X) :
    T*(q^(i-L))^2 ≤ X := by
  rcases le_total i L with hi | hi
  · simpa [Nat.sub_eq_zero_of_le hi] using ht
  refine (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans ?_
  rw [mul_assoc,← mul_pow,← pow_add,Nat.add_sub_of_le hi]
  exact hx

theorem shifted_floor {A K : ℝ} (h : A < K) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ i : ℕ,
      floor d A * (1/2)^(i-L) ≤ 1/4 * (1/2)^i * floor d K := by
  filter_upwards [floor_compare h (show (0:ℝ) < 1/4 * (1/2)^L by positivity)] with d hd i
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1/2:ℝ)^(i-L))).trans ?_
  rw [mul_right_comm _ (floor d K),mul_assoc (1/4:ℝ),← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num))
      (floor_pos _ _).le

end Quantitative.Tail
#print axioms Quantitative.Tail.start_large
#print axioms Quantitative.Tail.shape_start
#print axioms Quantitative.Tail.window_ratio
#print axioms Quantitative.Tail.shifted_index
#print axioms Quantitative.Tail.shifted_floor
