import StrongZonalQ

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

open Quantitative.Code (PSD)
variable {I : Type} [Fintype I]

def moment (v : I → Vec n) (k l : ℕ) :=
  ∑ i, ∑ j, Q k (v i) (v j)*Q l (v i) (v j)

theorem one_psd : PSD (fun _ _ : Vec n => (1:ℝ)) := by
  intro I _ _ a
  simp only [mul_one,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

theorem Q_psd {f : Vec n → Vec n → ℝ} (hf : PSD f) (hn : 4 ≤ n) (k : ℕ) :
    PSD (fun x y => Q k x y*f x y) := by
  obtain ⟨J,t,g,_,he⟩ := gram hn k
  have hh := hf.gram (fun x j => g j x)
  intro I _ v a
  refine (mul_nonneg (weight_pos hn k).le (hh I v a)).trans_eq ?_
  rw [mul_sum]
  simp only [Q,P,he]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem moment_nn (hn : 4 ≤ n) (v : I → Vec n) (k l : ℕ) : 0 ≤ moment v k l := by
  have hh := (Q_psd (Q_psd one_psd hn l) hn k).mass_nonneg v
  simpa only [Quantitative.Code.mass,mul_one,moment] using hh

theorem moment_zero (v : I → Vec n) :
    moment v 0 0 = (Fintype.card I:ℝ)^2 := by simp [moment,Q_zero,pow_two]

theorem recurrence (hn : 4 ≤ n) {v : I → Vec n} (hv : ∀ i, len (v i) = 1) (k l : ℕ) :
    moment v (k+1) l+b n k*moment v (k-1) l =
    moment v k (l+1)+b n l*moment v k (l-1) := by
  simp only [moment,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination Q k (v i) (v j)*Q_step hn (hv i) (hv j) l -
    Q l (v i) (v j)*Q_step hn (hv i) (hv j) k

end Quantitative.Zonal
#print axioms Quantitative.Zonal.moment_nn
#print axioms Quantitative.Zonal.recurrence
