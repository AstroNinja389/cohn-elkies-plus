import StrongExpansion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal coordinates adapted to two points. The construction also
works at coincident and antipodal points. -/
noncomputable section
open Real Set MeasureTheory Submodule Metric Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

abbrev UnitSphere (V : Type) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)
abbrev Frame (m : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthonormalBasis (Fin (2*m+4)) ℝ V

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

def axis (x : V) (v : UnitSphere V) := ⟪x,(v:V)⟫
def dot (x y : UnitSphere V) := axis (x:V) y

theorem axis_cont (x : V) : Continuous (axis x) :=
  continuous_const.inner continuous_subtypeVal

theorem dot_bound (x y : UnitSphere V) : |dot x y| ≤ 1 := by
  simpa only [dot,axis,norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x:V) (y:V)

theorem frame_at (b : Frame m V) (x : UnitSphere V) :
    ∃ c : Frame m V, c 0 = (x:V) := by
  refine ⟨b.map (ℝ ∙ (b 0 - (x:V)))ᗮ.reflection, ?_⟩
  rw [OrthonormalBasis.map_apply]
  exact reflection_sub ((b.norm_eq_one 0).trans (norm_eq_of_mem_sphere x).symm)

theorem frame_pair (b : Frame m V) (x : UnitSphere V) (y : V) (hy : ‖y‖ = 1) :
    ∃ c : Frame m V, c 0 = (x:V) ∧
      y = ⟪(x:V),y⟫ • c 0 + side ⟪(x:V),y⟫ • c (Fin.succ 0) := by
  obtain ⟨d,hd⟩ := frame_at b x
  let t := ⟪(x:V),y⟫
  let u := y - t • (x:V)
  let v := side t • d (Fin.succ 0)
  have he : ‖v‖ = ‖u‖ := by
    have hu : ‖u‖^2 = 1-t^2 := by
      unfold u
      rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere, hy, real_inner_smul_right,
        real_inner_comm (x:V) y, Real.norm_eq_abs, mul_one, sq_abs]
      change _ - 2 * (t*t) + t^2 = _
      ring
    unfold v
    rw [norm_smul,d.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (side_nonneg _)]
    unfold side
    rw [← hu, sqrt_sq (norm_nonneg _)]
  let R := (ℝ ∙ (v-u))ᗮ.reflection
  have hr : R (x:V) = (x:V) := by
    apply (reflection_eq_self_iff _).mpr
    rw [mem_orthogonal_singleton_iff_inner_left]
    have h₀ : ⟪(x:V), d (Fin.succ 0)⟫ = 0 := by
      rw [← hd, d.inner_eq_ite, ite_eq_right (Fin.succ_ne_zero _).symm]
    unfold v u
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      h₀, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    unfold t
    ring
  have hv : R v = u := reflection_sub he
  refine ⟨d.map R, by rw [OrthonormalBasis.map_apply, hd, hr], ?_⟩
  rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hd, hr, ← map_smul]
  change y = t • (x:V) + R v
  rw [hv]
  exact (add_sub_cancel _ _).symm

theorem frame_squares (b : Frame m V) (v : UnitSphere V) :
    (∑ i : Fin (2*m+2), axis (b i.succ.succ) v ^ 2) =
      1-axis (b 0) v^2-axis (b (Fin.succ 0)) v^2 := by
  have he : (∑ i, axis (b i) v ^ 2) = 1 := by
    rw [← show ⟪(v:V),(v:V)⟫ = 1 by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow],
      ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by unfold axis; rw [real_inner_comm (b i),sq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  linarith

end Quantitative.Code
#print axioms Quantitative.Code.frame_pair
#print axioms Quantitative.Code.frame_squares
