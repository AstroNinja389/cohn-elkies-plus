import StrongLambertNodes

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

theorem resolvent {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    massAt t/(node s-node t) = 2*sinh s*(1/sinh (t-s)-1/sinh (t+s)) := by
  have ha := sinh_pos_iff.mpr ht
  have hb := sinh_pos_iff.mpr hs
  have hd : sinh (t-s) ≠ 0 := sinh_ne_zero.mpr (sub_ne_zero.mpr h.symm)
  have hc : 0 < sinh (t+s) := by positivity
  have hf : sinh (t-s)*sinh (t+s) = sinh t^2-sinh s^2 := by
    rw [sinh_sub,sinh_add]
    linear_combination sinh t^2*cosh_sq_sub_sinh_sq s - sinh s^2*cosh_sq_sub_sinh_sq t
  have he : node s-node t = sinh (t-s)*sinh (t+s)/(4*sinh s^2*sinh t^2) := by
    rw [hf,node,node]
    field_simp
  rw [mass_eq ht,he]
  field_simp
  rw [sinh_sub,sinh_add]
  ring

variable {t : ℝ} (ht : 0 < t)
include ht

theorem mesh_pos (i : ℕ) : 0 < mesh t i := by unfold mesh; positivity

theorem mesh_strict : StrictMono (mesh t) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr h) _) ht

theorem odd_inc : StrictMono (odd t) := by
  intro i j h
  exact mesh_strict ht (by omega : 2*i < 2*j)

theorem odd_pos (i : ℕ) : 0 < odd t i := mesh_pos ht _
theorem even_pos (i : ℕ) : 0 < even t i := mesh_pos ht _

theorem odd_even (i : ℕ) : odd t i < even t i := mesh_strict ht (Nat.lt_succ_self _)

theorem even_odd (i : ℕ) : even t i < odd t (i+1) :=
  mesh_strict ht (by omega : 2*i+1 < 2*(i+1))

theorem resolvent_mesh (j i : ℕ) :
    massAt (odd t i)/(node (even t j)-node (odd t i)) =
    2*sinh (even t j)*(1/sinh (odd t i-even t j)-1/sinh (odd t i+even t j)) :=
  resolvent (even_pos ht j) (odd_pos ht i) (fun h => by
    have := (mesh_strict ht).injective h
    omega)

end Quantitative.Lambert
#print axioms Quantitative.Lambert.resolvent_mesh
