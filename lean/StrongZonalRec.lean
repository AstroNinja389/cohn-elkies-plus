import StrongZonalTrace

/-! The two entries at degree k are Pₖ and k Pₖ₋₁.
The homogeneous normalization has Pₖ(x,x) = 1 for unit x. -/
noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

def gap (n k : ℕ) : ℝ := n+2*(k:ℝ)-2
def den (n k : ℕ) : ℝ := n+(k:ℝ)-2
def raise (k : ℕ) (p q : Form n) :=
  Form.scale (den n k)⁻¹
    ((Form.scale (gap n k) ((innerF n).mul p)).sub ((radii n).mul q))
def lower (k : ℕ) (p : Form n) := Form.scale ((k:ℝ)+1) p
def pair (n : ℕ) : ℕ → Form n × Form n
  | 0 => (one n,Form.scale 0 (one n))
  | k+1 => (raise k (pair n k).1 (pair n k).2,lower k (pair n k).1)

def back (k : ℕ) (p q : Form n) (x y : Vec n) :=
  (gap n k-2)*prod x y*q.val x y-(k:ℝ)*(den n k-1)*p.val x y

structure Identities (k : ℕ) (p q : Form n) : Prop where
  euler : ∀ x y, p.gradDot x y x = k*p.val x y
  cross : ∀ x y, p.gradDot x y y = len y*q.val x y
  trace : ∀ x y, p.trace x y = gap n k*q.val x y
  prevE : ∀ x y, q.gradDot x y x = ((k:ℝ)-1)*q.val x y
  prevC : ∀ x y, len x*q.gradDot x y y = back k p q x y
  prevT : ∀ x y, len x*len y*q.trace x y = (gap n k-2)*back k p q x y

theorem initial (n : ℕ) : Identities 0 (pair n 0).1 (pair n 0).2 := by
  constructor <;> intros <;> simp [pair,one,Form.scale,Form.gradDot,Form.trace,back]

variable {k : ℕ} {p q : Form n}

theorem den_pos (hn : 4 ≤ n) (k : ℕ) : 0 < den n k := by
  unfold den
  linarith [show (4:ℝ) ≤ n by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) k]

theorem gap_pos (hn : 4 ≤ n) (k : ℕ) : 0 < gap n k := by
  unfold gap
  linarith [show (4:ℝ) ≤ n by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) k]

theorem raise_val (k : ℕ) (p q : Form n) (x y : Vec n) :
    (raise k p q).val x y =
      (gap n k*prod x y*p.val x y-len x*len y*q.val x y)/den n k := by
  simp only [raise,Form.scale,Form.sub,Form.mul,innerF,radii,div_eq_inv_mul]
  ring

theorem back_step (hn : 4 ≤ n) (k : ℕ) (p q : Form n) (x y : Vec n) :
    back (k+1) (raise k p q) (lower k p) x y =
      ((k:ℝ)+1)*(len x*len y*q.val x y) := by
  rw [back,raise_val,show gap n (k+1)-2 = gap n k by simp [gap]; ring,
    show den n (k+1)-1 = den n k by simp [den]; ring]
  simp only [lower,Form.scale,Nat.cast_add,Nat.cast_one]
  field_simp [(den_pos hn k).ne']
  ring

end Quantitative.Zonal
#print axioms Quantitative.Zonal.initial
#print axioms Quantitative.Zonal.back_step
