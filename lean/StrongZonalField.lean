import StrongKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Symmetric polynomial kernels in two Euclidean vectors.
Keep the first derivative and the diagonal of the mixed derivative. -/
noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
def move (x : Vec n) (i : Fin n) (t : ℝ) := x+t • Pi.single i (1:ℝ)
@[simp] theorem move_zero (x : Vec n) (i : Fin n) : move x i 0 = x := by simp [move]

structure Form (n : ℕ) where
  val : Vec n → Vec n → ℝ
  grad : Vec n → Vec n → Fin n → ℝ
  diag : Vec n → Vec n → Fin n → ℝ
  sym : ∀ x y, val x y = val y x
  first : ∀ x y i, HasDerivAt (fun t => val (move x i t) y) (grad x y i) 0
  mixed : ∀ x y i, HasDerivAt (fun t => grad x (move y i t) i) (diag x y i) 0

namespace Form

theorem second (p : Form n) (x y : Vec n) (i : Fin n) :
    HasDerivAt (fun t => p.val x (move y i t)) (p.grad y x i) 0 := by
  simp_rw [p.sym x]
  exact p.first y x i

def sub (p q : Form n) : Form n where
  val x y := p.val x y-q.val x y
  grad x y i := p.grad x y i-q.grad x y i
  diag x y i := p.diag x y i-q.diag x y i
  sym x y := by rw [p.sym,q.sym]
  first x y i := (p.first x y i).fun_sub (q.first x y i)
  mixed x y i := (p.mixed x y i).fun_sub (q.mixed x y i)

def scale (a : ℝ) (p : Form n) : Form n where
  val x y := a*p.val x y
  grad x y i := a*p.grad x y i
  diag x y i := a*p.diag x y i
  sym x y := by rw [p.sym]
  first x y i := (p.first x y i).const_mul a
  mixed x y i := (p.mixed x y i).const_mul a

def mul (p q : Form n) : Form n where
  val x y := p.val x y*q.val x y
  grad x y i := p.grad x y i*q.val x y+p.val x y*q.grad x y i
  diag x y i := p.diag x y i*q.val x y+p.grad x y i*q.grad y x i+
    (p.grad y x i*q.grad x y i+p.val x y*q.diag x y i)
  sym x y := by rw [p.sym,q.sym]
  first x y i := by
    simpa only [move_zero] using (p.first x y i).fun_mul (q.first x y i)
  mixed x y i := by
    simpa only [move_zero] using ((p.mixed x y i).fun_mul (q.second x y i)).fun_add
      ((p.second x y i).fun_mul (q.mixed x y i))

def trace (p : Form n) (x y : Vec n) := ∑ i, p.diag x y i
def gradDot (p : Form n) (x y z : Vec n) := ∑ i, p.grad x y i*z i

end Form
end Quantitative.Zonal
#print axioms Quantitative.Zonal.Form.mul
