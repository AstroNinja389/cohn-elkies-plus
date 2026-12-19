import StrongOrbitMean

noncomputable section
open Real Set MeasureTheory Quantitative.Code SpherePacking.Alternative
open scoped RealInnerProductSpace
namespace Quantitative.Orbit

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

theorem zonal_form (b : Frame m V) {F : UnitSphere V → UnitSphere V → ℝ}
    (hc : Continuous (Function.uncurry F))
    (hr : ∀ (R : V ≃ₗᵢ[ℝ] V) x y, F (onSphere R x) (onSphere R y) = F x y) :
    ∃ f : ℝ → ℝ, Continuous f ∧ zonal dot f = F := by
  let e : UnitSphere V := ⟨b 0,mem_sphere_zero_iff_norm.mpr (b.norm_eq_one _)⟩
  let u := fun t : ℝ => max (-1) (min 1 t)
  have hc' : Continuous u := continuous_const.max (continuous_const.min continuous_id)
  let v := fun t => u t • b 0 + side (u t) • b (Fin.succ 0)
  have hv : Continuous v :=
    (hc'.smul continuous_const).add
      ((continuous_const.sub (hc'.pow 2)).sqrt.smul continuous_const)
  have hn (t : ℝ) : ‖v t‖ = 1 := by
    have hu : u t ∈ Icc (-1:ℝ) 1 :=
      ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    have h : ‖v t‖^2 = 1 := by
      unfold v
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        b.inner_eq_ite,ite_eq_right (Fin.succ_ne_zero _).symm,norm_smul,norm_smul,
        b.norm_eq_one,b.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
        sq_abs,sq_abs,side_sq hu]
      ring
    nlinarith [norm_nonneg (v t)]
  let w : ℝ → UnitSphere V := fun t => ⟨v t,mem_sphere_zero_iff_norm.mpr (hn t)⟩
  refine ⟨fun t => F e (w t),hc.comp (continuous_const.prodMk (hv.subtype_mk _)),?_⟩
  funext x y
  obtain ⟨c,hx,hy⟩ := frame_pair b x (y:V) (norm_eq_of_mem_sphere y)
  let R := b.equiv c (Equiv.refl _)
  have hx' : onSphere R e = x :=
    Subtype.ext ((b.equiv_apply_basis c (Equiv.refl _) 0).trans hx)
  have hy' : onSphere R (w (dot x y)) = y := by
    apply Subtype.ext
    change R (v (dot x y)) = (y:V)
    obtain ⟨hl,hh⟩ := abs_le.mp (dot_bound x y)
    unfold v R u
    rw [min_eq_right hh,max_eq_right hl,map_add,map_smul,map_smul,
      OrthonormalBasis.equiv_apply_basis,OrthonormalBasis.equiv_apply_basis]
    exact hy.symm
  exact (hr R e (w (dot x y))).symm.trans (by rw [hx',hy'])

theorem gram_cont {X : Type} [TopologicalSpace X] {B : X → X → ℝ} (hb : FiniteGram B) :
    Continuous (Function.uncurry B) := by
  obtain ⟨E,_,_,_,p,hp,_,h⟩ := hb
  change Continuous (fun z : X × X => B z.1 z.2)
  simp only [h]
  exact (hp.comp continuous_fst).inner (hp.comp continuous_snd)

end Quantitative.Orbit
#print axioms Quantitative.Orbit.zonal_form
