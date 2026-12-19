import StrongSurface
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Real Set Submodule Filter Topology MeasureTheory Quantitative.Code
open scoped RealInnerProductSpace
namespace Quantitative.Orbit

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def motion (x y : UnitSphere V) :=
  ((ℝ ∙ ((x:V)+(x:V)))ᗮ.reflection).trans ((ℝ ∙ ((x:V)+(y:V)))ᗮ.reflection)

theorem motion_origin (x z : UnitSphere V) : onSphere (motion x x) z = z := by
  apply Subtype.ext
  simp only [onSphere,motion,LinearIsometryEquiv.trans_apply,reflection_reflection]

theorem motion_target (x y : UnitSphere V) : onSphere (motion x y) x = y := by
  have he (z : UnitSphere V) : (ℝ ∙ ((x:V)+(z:V)))ᗮ.reflection x = -(z:V) := by
    rw [← sub_neg_eq_add]
    exact reflection_sub (by rw [norm_neg,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere])
  apply Subtype.ext
  change (ℝ ∙ ((x:V)+(y:V)))ᗮ.reflection ((ℝ ∙ ((x:V)+(x:V)))ᗮ.reflection x) = _
  rw [he,map_neg,he,neg_neg]

theorem reflect_cont {X : Type} [TopologicalSpace X] {u v : X → V} {p : X}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) (hn : u p ≠ 0) :
    ContinuousAt (fun x => (ℝ ∙ u x)ᗮ.reflection (v x)) p := by
  simp only [reflection_orthogonal_apply,reflection_singleton_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  have hh := (hu.inner (𝕜 := ℝ) hv).div (hu.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  exact (((hh.smul hu).const_smul (2:ℕ)).sub hv).neg

theorem motion_cont (x z : UnitSphere V) :
    ContinuousAt (fun p : UnitSphere V × UnitSphere V => onSphere (motion x p.1) p.2) (x,z) := by
  have hn : (x:V)+(x:V) ≠ 0 := by
    rw [← two_smul ℝ (x:V)]
    exact smul_ne_zero (by norm_num) (by
      intro he
      simpa only [he,norm_zero,zero_ne_one] using norm_eq_of_mem_sphere x)
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  let R := (ℝ ∙ ((x:V)+(x:V)))ᗮ.reflection
  have hu : Continuous (fun p : UnitSphere V × UnitSphere V => (x:V)+(p.1:V)) :=
    continuous_const.add (continuous_subtypeVal.comp continuous_fst)
  have hv : Continuous (fun p : UnitSphere V × UnitSphere V => R (p.2:V)) :=
    R.continuous.comp (continuous_subtypeVal.comp continuous_snd)
  exact reflect_cont hu.continuousAt hv.continuousAt hn

end Quantitative.Orbit
#print axioms Quantitative.Orbit.motion_cont
