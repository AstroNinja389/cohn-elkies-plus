import StrongPolynomial

/-! Uniform comparison without a singular smoothing kernel.
The truncation degree need not enter the incidence prefactor. -/
noncomputable section
open Real Finset
namespace Quantitative.Code

theorem trunc_upper (m n : ℕ) {u X : ℝ} (hX : 0 ≤ X) (hu : X ≤ 1 - u^2) :
    X^m * trunc m n u ≤ 1 := by
  let G := ∑ i ∈ range n, (u^2)^i
  have hg : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have h : X*G ≤ 1 := by
    have hh : (u^2-1)*G = (u^2)^n-1 := mul_geom_sum _ _
    linarith [mul_le_mul_of_nonneg_right hu hg, pow_nonneg (sq_nonneg u) n]
  unfold trunc
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hX hg) h

theorem series_lower (n : ℕ) {q X ε : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : 0 < ε) (hx : 0 ≤ X)
    (hn : 1 ≤ n * (ε*X)) (hg : 1-q ≤ (1+4*ε)*X) :
    1-5*ε ≤ X * ∑ i ∈ range n, q^i := by
  let G := ∑ i ∈ range n, q^i
  have hs : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have h₁ : n * q^n ≤ G := by
    have hh := sum_le_sum (s := range n) (fun i hi =>
      pow_le_pow_of_le_one hq hq' (le_of_lt (mem_range.mp hi)))
    simpa [G] using hh
  have h₂ : q^n ≤ ε*X*G := by
    calc
      q^n ≤ n * (ε*X) * q^n := le_mul_of_one_le_left (by positivity) hn
      _ = ε*X * (n * q^n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have heq : (q-1)*G = q^n-1 := mul_geom_sum _ _
  have h₃ : 1 ≤ (1+5*ε)*(X*G) := by
    linarith only [heq, h₂, mul_le_mul_of_nonneg_right hg hs]
  apply le_of_mul_le_mul_left _ (show 0 < 1+5*ε by positivity)
  change (1+5*ε)*(1-5*ε) ≤ (1+5*ε)*(X*G)
  linarith [sq_nonneg ε]

theorem trunc_lower (m n : ℕ) {u X ε : ℝ}
    (hu : u^2 ≤ 1) (he : 0 < ε) (he' : 5*ε ≤ 1)
    (hm : 10*m*ε ≤ 1) (hx : 0 ≤ X)
    (hn : 1 ≤ n * (ε*X)) (hg : 1-u^2 ≤ (1+4*ε)*X) :
    1/2 ≤ X^m * trunc m n u := by
  unfold trunc
  rw [← mul_pow]
  have h := series_lower n (sq_nonneg u) hu he hx hn hg
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith) h m)
  have h₁ := one_add_mul_le_pow (show -2 ≤ -(5*ε) by linarith) m
  rw [sub_eq_add_neg]
  linarith only [hm, h₁]

end Quantitative.Code
#print axioms Quantitative.Code.trunc_upper
#print axioms Quantitative.Code.series_lower
#print axioms Quantitative.Code.trunc_lower
