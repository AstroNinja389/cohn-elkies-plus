import StrongFrame

/-! Equatorial symmetry follows from invariance under hyperplane
reflections. No choice of a conditional probability is required. -/
noncomputable section
open Real Set MeasureTheory Submodule Metric Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def onSphere (R : V ≃ₗᵢ[ℝ] V) (x : UnitSphere V) : UnitSphere V :=
  ⟨R x, mem_sphere_zero_iff_norm.mpr ((R.norm_map _).trans (norm_eq_of_mem_sphere x))⟩

theorem flip_axis (u v : V) (x : UnitSphere V) :
    axis v (onSphere (ℝ ∙ u)ᗮ.reflection x) =
      axis ((ℝ ∙ u)ᗮ.reflection v) x := by
  unfold axis onSphere
  rw [LinearIsometryEquiv.inner_map_eq_flip, reflection_symm]

theorem keep_axis {u v : V} (h : ⟪u,v⟫ = 0) (x : UnitSphere V) :
    axis v (onSphere (ℝ ∙ u)ᗮ.reflection x) = axis v x := by
  rw [flip_axis, reflection_mem_subspace_eq_self
    (mem_orthogonal_singleton_iff_inner_right.mpr h)]

theorem reverse_axis (u : V) (x : UnitSphere V) :
    axis u (onSphere (ℝ ∙ u)ᗮ.reflection x) = -axis u x := by
  rw [flip_axis, reflection_orthogonalComplement_singleton_eq_neg]
  exact inner_neg_left _ _

variable [MeasurableSpace V] {μ : Measure (UnitSphere V)}

def Invariant (μ : Measure (UnitSphere V)) : Prop :=
  ∀ (R : V ≃ₗᵢ[ℝ] V) (f : UnitSphere V → ℝ),
    (∫ x, f (onSphere R x) ∂μ) = ∫ x, f x ∂μ

theorem Invariant.swap (h : Invariant μ) (x y : UnitSphere V) (f g : ℝ → ℝ) :
    (∫ v, f (dot x v) * g (dot y v) ∂μ) = ∫ v, f (dot y v) * g (dot x v) ∂μ := by
  let R := (ℝ ∙ ((x:V)-(y:V)))ᗮ.reflection
  have hx : R x = (y:V) := reflection_sub (by rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere])
  have hy : R y = (x:V) := by
    rw [← hx]
    exact reflection_reflection _ _
  rw [← h R (fun v => f (dot x v) * g (dot y v))]
  simp only [dot, R, flip_axis, show (ℝ ∙ ((x:V)-(y:V)))ᗮ.reflection (x:V) = y from hx,
    show (ℝ ∙ ((x:V)-(y:V)))ᗮ.reflection (y:V) = x from hy]

theorem Invariant.odd (h : Invariant μ) (u : V) (f : UnitSphere V → ℝ)
    (hf : ∀ x, f (onSphere (ℝ ∙ u)ᗮ.reflection x) = - f x) :
    (∫ x, f x ∂μ) = 0 := by
  have he := h (ℝ ∙ u)ᗮ.reflection f
  simp_rw [hf,integral_neg] at he
  linarith

variable {m : ℕ}

theorem Invariant.equator (h : Invariant μ) (b : Frame m V) :
    Equator μ m (axis (b 0)) (axis (b (Fin.succ 0)))
      (fun i => axis (b i.succ.succ)) := by
  refine ⟨axis_cont _, axis_cont _, fun _ => axis_cont _, ?_, frame_squares b, ?_, ?_⟩
  · intro x
    apply abs_le.mp
    simpa only [axis,b.norm_eq_one,norm_eq_of_mem_sphere,mul_one] using
      abs_real_inner_le_norm (b 0) (x:V)
  · intro f _
    refine h.odd (b (Fin.succ 0)) _ fun x => ?_
    have he : ⟪b (Fin.succ 0), b 0⟫ = 0 := by simp [b.inner_eq_ite]
    simp only [keep_axis he,reverse_axis,mul_neg]
  · intro f _ i j r
    let a := b (Fin.succ 0)
    let d := b i.succ.succ
    let u := d-r • a
    let v := a+r • d
    have hu : ⟪u,b 0⟫ = 0 := by
      simp [u,d,a,inner_sub_left,real_inner_smul_left,b.inner_eq_ite]
    have hv : ⟪u,v⟫ = 0 := by
      have hi : i.succ.succ ≠ 1 := by simpa using
        (show i.succ.succ ≠ Fin.succ 0 from fun eq => Fin.succ_ne_zero i (Fin.succ_inj.mp eq))
      simp [u,v,d,a,inner_sub_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,b.inner_eq_ite,hi,Ne.symm hi]
    have hu' (x : UnitSphere V) : axis d x - r * axis a x = axis u x := by
      unfold axis u; rw [inner_sub_left,real_inner_smul_left]
    have hv' (x : UnitSphere V) : axis a x + r * axis d x = axis v x := by
      unfold axis v; rw [inner_add_left,real_inner_smul_left]
    change (∫ x, f (axis (b 0) x) * (axis d x-r*axis a x) *
      (axis a x+r*axis d x)^(j+1) ∂μ) = 0
    simp_rw [hu',hv']
    refine h.odd u _ fun x => ?_
    simp only [keep_axis hu,keep_axis hv,reverse_axis,mul_neg,neg_mul]

end Quantitative.Code
#print axioms Quantitative.Code.Invariant.swap
#print axioms Quantitative.Code.Invariant.equator
