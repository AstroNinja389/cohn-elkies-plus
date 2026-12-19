import StrongZonalMass

/-! A lower bound for the squared kernel from the three-term recurrence.
It needs only positivity and the increasing recurrence coefficients. -/
noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

variable {I : Type} [Fintype I] {v : I → Vec n} (hn : 4 ≤ n) (hv : ∀ i, len (v i) = 1)
include hn hv

theorem moment_step (k l : ℕ) (hl : k < l) :
    b n l*moment v k (l-1) ≤ moment v (k+1) l := by
  induction k generalizing l with
  | zero =>
    have hh := recurrence hn hv 0 l
    rw [b_zero] at hh
    linarith only [hh,moment_nn hn v 0 (l+1)]
  | succ k ih =>
    have he := ih (l+1) (by omega)
    rw [Nat.add_sub_cancel] at he
    have hu := mul_le_mul_of_nonneg_right (b_mono hn (show k+1 ≤ l+1 by omega))
      (moment_nn hn v k l)
    have hh := recurrence hn hv (k+1) l
    rw [Nat.add_sub_cancel] at hh
    linarith only [hu,hh,he]

theorem moment_diag (k : ℕ) :
    baseMass n k*(Fintype.card I:ℝ)^2 ≤ moment v k k := by
  induction k with
  | zero => rw [baseMass,moment_zero,one_mul]
  | succ k ih =>
    have hh := moment_step hn hv k (k+1) (by omega)
    rw [Nat.add_sub_cancel] at hh
    rw [baseMass,mul_comm (baseMass n k),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (b_pos hn k).le).trans hh

end Quantitative.Zonal
#print axioms Quantitative.Zonal.moment_diag
