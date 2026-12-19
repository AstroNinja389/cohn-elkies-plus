import StrongReflections
import StrongSphere

/-! The two-coordinate law follows from finite-dimensional reflection
invariance. The transverse density is normalized by its zeroth moment. -/
noncomputable section
open Real Set MeasureTheory Submodule Metric Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure (UnitSphere V)} [IsFiniteMeasure μ] {m : ℕ}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem even_direction (x y : UnitSphere V) :
    ∃ z : V, ‖z‖ = 1 ∧ ⟪(x:V),z⟫ = |dot x y| ∧
      ∀ v : UnitSphere V, axis z v ^ 2 = dot y v ^ 2 := by
  rcases le_total 0 (dot x y) with h | h
  · exact ⟨y,norm_eq_of_mem_sphere _,(abs_of_nonneg h).symm,fun _ => rfl⟩
  · refine ⟨-(y:V), by rw [norm_neg,norm_eq_of_mem_sphere], ?_, ?_⟩
    · rw [inner_neg_right, abs_of_nonpos h]; rfl
    · intro v
      unfold dot axis
      rw [inner_neg_left, neg_sq]

theorem Invariant.slicing (h : Invariant μ) (b : Frame m V)
    (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (x y : UnitSphere V) :
    smooth μ (weight dot m n (moment m 0/2)) (zonal dot f) x y =
      average μ m n |dot x y| (dot x) (zonal dot f x) := by
  obtain ⟨z,hz,he,hv⟩ := even_direction x y
  obtain ⟨d,hx,hd⟩ := frame_pair b x z hz
  rw [hx, he] at hd
  have ha (v : UnitSphere V) : dot y v ^ 2 =
      (|dot x y| * axis (d 0) v + side |dot x y| * axis (d (Fin.succ 0)) v)^2 := by
    rw [← hv, hd, hx]
    unfold axis
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hi := (h.equator d).polynomial hf |dot x y| n
  have hx' : axis (d 0) = dot x := by rw [hx]; rfl
  rw [hx'] at hi
  have ht (v : UnitSphere V) :
      weight dot m n (moment m 0/2) y v * zonal dot f x v =
      (moment m 0/2) * (f (dot x v) *
        trunc m n (|dot x y| * dot x v + side |dot x y| * axis (d (Fin.succ 0)) v)) := by
    unfold weight zonal trunc
    rw [ha,hx']
    ring
  unfold smooth applyKernel average
  simp_rw [ht,integral_const_mul]
  unfold zonal
  linarith only [hi]

theorem Invariant.law (h : Invariant μ) (b : Frame m V) :
    SphereLaw μ dot m (moment m 0/2) := by
  refine ⟨?_, ?_, fun _ _ => real_inner_comm _ _, ?_, dot_bound, ?_,
    fun x y f g _ _ => h.swap x y f g, fun n _ hf => h.slicing b n hf⟩
  · apply div_nonneg _ (by norm_num)
    refine setIntegral_nonneg measurableSet_Icc (fun z hz => ?_)
    rw [← side_sq hz]
    positivity
  · refine ⟨Fin (2*m+4), inferInstance, fun i => axis (b i), fun _ => axis_cont _, ?_⟩
    intro x y
    unfold dot axis
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) (x:V)]
  · intro x
    unfold dot axis
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  · intro y
    obtain ⟨d,hd⟩ := frame_at b y
    refine ⟨⟨d (Fin.succ 0),mem_sphere_zero_iff_norm.mpr (d.norm_eq_one _)⟩,?_⟩
    change ⟪d (Fin.succ 0),(y:V)⟫ = 0
    rw [← hd,d.inner_eq_ite,ite_eq_right (Fin.succ_ne_zero _)]

end Quantitative.Code
#print axioms Quantitative.Code.Invariant.slicing
#print axioms Quantitative.Code.Invariant.law
