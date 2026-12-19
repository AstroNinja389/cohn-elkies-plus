import StrongZonalWeights
import StrongZonalGram
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def P (k : ℕ) (x y : Vec n) := (pair n k).1.val x y
def Q (k : ℕ) (x y : Vec n) := weight n k*P k x y

theorem lower_val (k : ℕ) (x y : Vec n) : (pair n k).2.val x y = k*P (k-1) x y := by
  cases k with
  | zero => simp [pair,Form.scale]
  | succ k => simp [pair,lower,P,Form.scale]

theorem P_step {x y : Vec n} (hx : len x = 1) (hy : len y = 1) (k : ℕ) :
    P (k+1) x y = (gap n k*prod x y*P k x y-k*P (k-1) x y)/den n k := by
  change (raise k (pair n k).1 (pair n k).2).val x y = _
  rw [raise_val,hx,hy,lower_val,one_mul,one_mul]
  rfl

theorem Q_zero (x y : Vec n) : Q 0 x y = 1 := by simp [Q,P,weight,pair,one]

variable (hn : 4 ≤ n)
include hn

theorem Q_diag {x : Vec n} (hx : len x = 1) (k : ℕ) : Q k x x = weight n k := by
  suffices P k x x = 1 by rw [Q,this,mul_one]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [P_step hx hx,show prod x x = 1 from hx,ih k (by omega),ih (k-1) (by omega),
        div_eq_iff (den_pos hn k).ne']
      unfold den gap
      ring

theorem Q_step {x y : Vec n} (hx : len x = 1) (hy : len y = 1) (k : ℕ) :
    prod x y*Q k x y = Q (k+1) x y + b n k*Q (k-1) x y := by
  have hw : (k:ℝ)*weight n k = k*α n (k-1)*weight n (k-1) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel,weight]; ring
  simp only [Q,P_step hx hy,weight,b,β]
  have he : α n k = den n k/gap n k := rfl
  rw [he]
  field_simp [(gap_pos hn k).ne',(den_pos hn k).ne']
  linear_combination P (k-1) x y*hw

end Quantitative.Zonal
#print axioms Quantitative.Zonal.Q_diag
#print axioms Quantitative.Zonal.Q_step
