import StrongZonalField

noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

def prod (x y : Vec n) := ∑ i, x i*y i
def len (x : Vec n) := prod x x

theorem prod_comm (x y : Vec n) : prod x y = prod y x := by simp [prod,mul_comm]

theorem move_prod (x y : Vec n) (i : Fin n) (t : ℝ) :
    prod (move x i t) y = prod x y+t*y i := by
  simp [prod,move,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,mul_ite]

theorem move_len (x : Vec n) (i : Fin n) (t : ℝ) :
    len (move x i t) = len x + 2*x i*t + t^2 := by
  rw [len,move_prod,prod_comm,move_prod]
  simp [len,move]
  ring

theorem deriv_len (x : Vec n) (i : Fin n) :
    HasDerivAt (fun t => len (move x i t)) (2*x i) 0 := by
  simp_rw [move_len]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*x i)).const_add (len x)).fun_add
    ((hasDerivAt_id' (0:ℝ)).fun_pow 2)

def one (n : ℕ) : Form n where
  val _ _ := 1
  grad _ _ _ := 0
  diag _ _ _ := 0
  sym _ _ := rfl
  first _ _ _ := hasDerivAt_const _ _
  mixed _ _ _ := hasDerivAt_const _ _

def innerF (n : ℕ) : Form n where
  val := prod
  grad _ y i := y i
  diag _ _ _ := 1
  sym := prod_comm
  first x y i := by
    simp_rw [move_prod]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (y i)).const_add (prod x y)
  mixed x y i := by simpa [move] using (hasDerivAt_id' (0:ℝ)).const_add (y i)

def radii (n : ℕ) : Form n where
  val x y := len x*len y
  grad x y i := 2*x i*len y
  diag x y i := 2*x i*(2*y i)
  sym _ _ := mul_comm _ _
  first x y i := (deriv_len x i).mul_const (len y)
  mixed x y i := (deriv_len y i).const_mul (2*x i)

theorem len_smooth : ContDiff ℝ ∞ (len (n := n)) := by
  unfold len prod
  fun_prop

end Quantitative.Zonal
#print axioms Quantitative.Zonal.innerF
#print axioms Quantitative.Zonal.radii
