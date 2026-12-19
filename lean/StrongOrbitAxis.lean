import StrongOrbitGeneric

noncomputable section
open Real Set Submodule Quantitative.Code
open scoped RealInnerProductSpace Matrix
namespace Quantitative.Orbit

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem regular_axis (u : V) : Regular onSphere (axis u) := by
  let L : V →ₗ[ℝ] (UnitSphere V → ℝ) :=
    { toFun := axis
      map_add' := by intros; funext; exact inner_add_left _ _ _
      map_smul' := by intros; funext; exact real_inner_smul_left _ _ _ }
  have hf := (fg_iff_finiteDimensional (LinearMap.range L)).mpr inferInstance
  refine ⟨axis_cont _,hf.of_le (span_le.mpr ?_)⟩
  rintro _ ⟨R,rfl⟩
  refine ⟨R.symm u,funext fun x => ?_⟩
  exact (R.symm.inner_map_eq_flip u (x:V))

theorem regular_component (B : UnitSphere V → E)
    (h : ∀ x y, ⟪B x,B y⟫ = dot x y) (c : E) :
    Regular onSphere (fun x => ⟪c,B x⟫) := by
  let W := span ℝ (range B)
  have he : (fun x => ⟪c,B x⟫) = (fun x => ⟪W.starProjection c,B x⟫) := by
    funext x
    have hz := (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal c)
      (B x) (subset_span (mem_range_self x))
    rwa [real_inner_comm,inner_sub_left,sub_eq_zero] at hz
  rw [he]
  refine span_induction (p := fun v _ => Regular onSphere (fun x => ⟪v,B x⟫))
    ?_ ?_ ?_ ?_ (show W.starProjection c ∈ W from (W.orthogonalProjectionOnto c).property)
  · rintro _ ⟨x,rfl⟩
    simp only [h,dot]
    exact regular_axis _
  · simp only [inner_zero_left]
    exact Regular.const 0
  · intro u v _ _ hu hv
    simp only [inner_add_left]
    exact hu.add hv
  · intro a u _ hu
    simp only [real_inner_smul_left]
    exact (Regular.const a).mul hu

theorem regular_matrix {I J : Type} [Fintype I] [DecidableEq J]
    (B : UnitSphere V → Matrix I J ℝ)
    (h : ∀ x y, (B x)ᵀ * B y = dot x y • (1 : Matrix J J ℝ)) (i : I) (j : J) :
    Regular onSphere (fun x => B x i j) := by
  classical
  let v : UnitSphere V → EuclideanSpace ℝ I := fun x => WithLp.toLp 2 (fun k => B x k j)
  have hv : ∀ x y, ⟪v x,v y⟫ = dot x y := by
    intro x y
    simpa [PiLp.inner_apply,v,Real.inner_apply,Matrix.mul_apply,mul_comm]
      using congrArg (fun M => M j j) (h x y)
  simpa [v,EuclideanSpace.inner_single_left] using
    regular_component v hv (EuclideanSpace.single i 1)

end Quantitative.Orbit
#print axioms Quantitative.Orbit.regular_matrix
