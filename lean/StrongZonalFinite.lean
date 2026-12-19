import StrongZonalRayleigh

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def ratio (n k : ℕ) := weight n k^2/baseMass n k

theorem finite_code {I : Type} [Fintype I] (v : I → Vec n) (hn : 4 ≤ n)
    (hv : ∀ i, len (v i) = 1) {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ i j, i ≠ j → prod (v i) (v j) ≤ s)
    (k m : ℕ) {r : ℝ} (hr : 0 < r) (hb : r^2 ≤ b n (k+1)) (hgap : s < factor m*r) :
    (Fintype.card I:ℝ) ≤ total m r^2/(factor m*r-s)*ratio n (k+1) := by
  let f (x y : Vec n) := (band k m r x y)^2
  have hh := Code.mass_diag (B := fun x y => prod x y*f x y) v f s
    ((total m r*weight n (k+1))^2)
    (fun i j hij => mul_le_mul_of_nonneg_right (hsep i j hij) (sq_nonneg _))
    (fun i => by
      obtain ⟨hl,hu⟩ := band_diag hn (hv i) k m hr
      rw [show prod (v i) (v i) = 1 from hv i,one_mul]
      exact (pow_le_pow_left₀ hl hu 2).trans (le_add_of_nonneg_left (mul_nonneg hs (sq_nonneg _))))
  have he := (rayleigh v hn hv k m hr hb).trans hh
  have ht : (factor m*r-s)*square v k m r ≤ (Fintype.card I:ℝ)*(total m r*weight n (k+1))^2 := by
    change factor m*r*square v k m r ≤ s*square v k m r+_ at he
    linarith only [he]
  have hp := sub_pos.mpr hgap
  have hl := (mul_le_mul_of_nonneg_left (square_lower v hn hv k m hr) hp.le).trans ht
  have ha := base_pos hn (k+1)
  unfold ratio
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with h|h
  · rw [← h]
    positivity
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hp ha)]
  apply le_of_mul_le_mul_left _ h
  linarith only [hl]

end Quantitative.Zonal
#print axioms Quantitative.Zonal.finite_code
