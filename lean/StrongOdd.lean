import StrongSurface

/-! In dimension 2m+3 the first coordinate density is polynomial.
The equatorial argument applies directly with a zero pole. -/
noncomputable section
open Real Set MeasureTheory Submodule Metric Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

abbrev OddFrame (m : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthonormalBasis (Fin (2*m+3)) ℝ V

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] {μ : Measure (UnitSphere V)} {m : ℕ}

theorem Invariant.first (h : Invariant μ) (b : OddFrame m V) :
    Equator μ m (fun _ => 0) (axis (b 0)) (fun i => axis (b i.succ)) := by
  refine ⟨continuous_const,axis_cont _,fun _ => axis_cont _,fun _ => by norm_num,?_,?_,?_⟩
  · intro v
    have he : (∑ i, axis (b i) v ^ 2) = 1 := by
      rw [← show ⟪(v:V),(v:V)⟫ = 1 by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow],
        ← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ => by unfold axis; rw [real_inner_comm (b i),sq]
    rw [Fin.sum_univ_succ] at he
    linarith
  · intro f _
    refine h.odd (b 0) _ fun x => ?_
    simp only [reverse_axis,mul_neg]
  · intro f _ i j r
    let a := b 0
    let d := b i.succ
    let u := d-r • a
    let v := a+r • d
    have hv : ⟪u,v⟫ = 0 := by
      simp [u,v,d,a,inner_sub_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,b.inner_eq_ite,(Fin.succ_ne_zero i).symm]
    have hu' (x : UnitSphere V) : axis d x - r * axis a x = axis u x := by
      unfold axis u; rw [inner_sub_left,real_inner_smul_left]
    have hv' (x : UnitSphere V) : axis a x + r * axis d x = axis v x := by
      unfold axis v; rw [inner_add_left,real_inner_smul_left]
    change (∫ x, f 0 * (axis d x-r*axis a x) * (axis a x+r*axis d x)^(j+1) ∂μ) = 0
    simp_rw [hu',hv']
    refine h.odd u _ fun x => ?_
    simp only [keep_axis hv,reverse_axis,mul_neg,neg_mul]

variable [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem coordinate_poly (hdim : finrank ℝ V = 2*m+3) (y : UnitSphere V)
    {f : ℝ → ℝ} (hf : Expansion (fun _ z => f z)) :
    moment m 0 * (∫ v, f (dot y v) ∂probability V) =
      ∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * f z := by
  let b : OddFrame m V := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let d := b.map (ℝ ∙ (b 0 - (y:V)))ᗮ.reflection
  have hd : d 0 = (y:V) := by
    rw [show d 0 = _ from OrthonormalBasis.map_apply _ _ _]
    exact reflection_sub ((b.norm_eq_one 0).trans (norm_eq_of_mem_sphere y).symm)
  have he := (invariant_probability.first d).expand hf
  have hx : axis (d 0) = dot y := by rw [hd]; rfl
  simpa [hx,averageZ,side] using he

end Quantitative.Code
#print axioms Quantitative.Code.Invariant.first
#print axioms Quantitative.Code.coordinate_poly
