import StrongLambertSwap
import StrongLambertTransform

noncomputable section
open Real
namespace Quantitative.Lambert

def mesh (t : ℝ) (i : ℕ) := (i+1:ℝ)*t
def odd (t : ℝ) (i : ℕ) := mesh t (2*i)
def even (t : ℝ) (i : ℕ) := mesh t (2*i+1)
def w (t : ℝ) := exp (-t)/(1-exp (-t))^2
def entropy (t : ℝ) := 2*t*exp (-(2*t))/(1-exp (-(2*t)))-log (1-exp (-(2*t)))

theorem even_mesh (t : ℝ) (i : ℕ) : even t i = mesh (2*t) i := by
  unfold even mesh
  push_cast
  ring

theorem exp_mesh (t : ℝ) (i : ℕ) : exp (-mesh t i) = exp (-t)^(i+1) := by
  rw [← exp_natCast_mul]
  unfold mesh
  push_cast
  ring_nf

theorem sum_w {t : ℝ} (ht : 0 < t) : HasSum (fun i => w (mesh t i)) (v t) := by
  simp only [v,w,exp_mesh]
  exact swapped (exp_pos (-t)).le (exp_lt_one_iff.mpr (by linarith))

theorem sum_entropy {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => entropy (mesh t i)) (2*t*v (2*t)-u (2*t)) := by
  have he := (exp_pos (-(2*t))).le
  have hu : exp (-(2*t)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hh := ((V_sum he hu).hasSum.mul_left (2*t)).sub (U_sum he hu).hasSum
  change HasSum _ (2*t*v (2*t)-u (2*t)) at hh
  convert hh using 1
  ext i
  simp only [entropy,uTerm,vTerm,show 2*mesh t i = mesh (2*t) i by unfold mesh; ring,exp_mesh]
  unfold mesh
  ring

theorem mesh_odd {t a b : ℝ} {f : ℝ → ℝ}
    (h : HasSum (fun i => f (mesh t i)) a) (he : HasSum (fun i => f (mesh (2*t) i)) b) :
    HasSum (fun i => f (odd t i)) (a-b) := by
  have hs : Summable (fun i => f (odd t i)) :=
    h.summable.comp_injective (i := fun i : ℕ => 2*i) (by intro i j hh; dsimp at hh; omega)
  have h₂ : HasSum (fun i => f (mesh t (2*i+1))) b := by
    simpa only [← even_mesh,even] using he
  have ht := HasSum.even_add_odd (f := fun i => f (mesh t i)) hs.hasSum h₂
  rw [← ht.unique h,add_sub_cancel_right]
  exact hs.hasSum

end Quantitative.Lambert
#print axioms Quantitative.Lambert.mesh_odd
#print axioms Quantitative.Lambert.sum_entropy
