import StrongZonalRec

noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

variable {k : ℕ} {p q : Form n}

theorem raise_grad (k : ℕ) (p q : Form n) (x y z : Vec n) :
    (raise k p q).gradDot x y z =
      (gap n k*(prod y z*p.val x y+prod x y*p.gradDot x y z)-
        (2*prod x z*len y*q.val x y+len x*len y*q.gradDot x y z))/den n k := by
  rw [raise,Form.scale_grad,Form.sub_grad,Form.scale_grad,Form.mul_grad,Form.mul_grad,
    Form.inner_grad,Form.radii_grad,div_eq_inv_mul]
  rfl

theorem Identities.raise_cross (h : Identities k p q) (hn : 4 ≤ n) (x y : Vec n) :
    (raise k p q).gradDot x y y = len y*(lower k p).val x y := by
  rw [raise_grad,h.cross,show prod y y = len y from rfl,show len x*len y*q.gradDot x y y =
    len y*back k p q x y by rw [← h.prevC]; ring]
  simp only [lower,Form.scale]
  rw [div_eq_iff (den_pos hn k).ne']
  unfold back den gap
  ring

theorem Identities.raise_trace (h : Identities k p q) (hn : 4 ≤ n) (x y : Vec n) :
    (raise k p q).trace x y = gap n (k+1)*(lower k p).val x y := by
  rw [raise,Form.scale_trace,Form.sub_trace,Form.scale_trace,Form.inner_trace,
    Form.radii_trace,h.euler,h.euler,p.sym y x,h.trace,h.prevT,
    show 2*len y*q.gradDot y x x = 2*back k p q y x by rw [← h.prevC]; ring,
    show 2*len x*q.gradDot x y y = 2*back k p q x y by rw [← h.prevC]; ring]
  simp only [lower,Form.scale,back,prod_comm y x,p.sym y x,q.sym y x]
  rw [← div_eq_inv_mul,div_eq_iff (den_pos hn k).ne']
  unfold gap den
  push_cast
  ring

theorem Identities.step (h : Identities k p q) (hn : 4 ≤ n) :
    Identities (k+1) (raise k p q) (lower k p) := by
  refine ⟨?_,h.raise_cross hn,h.raise_trace hn,?_,?_,?_⟩
  · intro x y
    rw [raise_grad,raise_val,prod_comm y x,h.euler,h.prevE,show prod x x = len x from rfl]
    push_cast
    ring
  · intro x y
    rw [lower,Form.scale_grad,h.euler]
    simp only [Form.scale,Nat.cast_add,Nat.cast_one]
    ring
  · intro x y
    rw [back_step hn,lower,Form.scale_grad,h.cross]
    ring
  intro x y
  rw [back_step hn,lower,Form.scale_trace,h.trace]
  unfold gap
  push_cast
  ring

theorem identities (hn : 4 ≤ n) (k : ℕ) : Identities k (pair n k).1 (pair n k).2 := by
  induction k with
  | zero => exact initial n
  | succ k ih => exact ih.step hn

end Quantitative.Zonal
#print axioms Quantitative.Zonal.identities
