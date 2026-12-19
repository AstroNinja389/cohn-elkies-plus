import StrongOrbitNormalization

noncomputable section
open Real Matrix MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {J : Type} [Fintype J]

/-- Selection inside the kernel of W, with controlled trace and regular
entries. The witness Q for the nullity bound is completely arbitrary. -/
theorem selection (hd : 1 < Module.rank ℝ V)
    (W Q : UnitSphere V → Matrix J J ℝ) (d : ℝ)
    (hw : ∀ i j, Regular onSphere (fun x => W x i j))
    (hq : ∀ x, Scaled (Q x) 1 d) (he : ∀ x, W x * Q x = 0) :
    ∃ (P : UnitSphere V → Matrix J J ℝ) (c : UnitSphere V → ℝ) (k : ℝ),
      d ≤ k ∧ (∀ i j, Regular onSphere (fun x => P x i j)) ∧ Regular onSphere c ∧
      (∀ x, Scaled (P x) (c x) k) ∧ (∀ x, W x * P x = 0) ∧
      (∀ x, c x ≤ 1) ∧ 0.8 ≤ ∫ x, c x ∂probability V := by
  let _ : Nonempty (UnitSphere V) := (nonempty_of_measure_ne_zero
    (show probability V Set.univ ≠ 0 by simp)).to_subtype |>.map Subtype.val
  obtain ⟨P,c,k,hP,hc,⟨y,hy⟩,h,hs,hk⟩ := kernel W hw Finset.univ
  have hpq : P y * Q y = c y • Q y := by
    ext i j
    have hv := hk y (fun l => Q y l j) (fun l _ =>
      show (W y * Q y) l j = 0 by rw [he]; rfl)
    exact congrFun hv i
  have hp : ∀ x, W x * P x = 0 := by
    intro x
    ext i j
    have hv := hs x i (Finset.mem_univ _)
    change (W x i ᵥ* P x) j = 0
    rw [← mulVec_transpose,(h x).symm,hv]
    rfl
  obtain ⟨r,hr,hr0,hr1,hm⟩ := normalize (probability V) hc (fun x => (h x).nn)
    (hc.ae_ne_zero hd ⟨y,hy.ne'⟩)
  refine ⟨fun x => r x • P x,fun x => r x*c x,k,(h y).trace_le hy (hq y) hpq,
    fun i j => hr.mul (hP i j),hr.mul hc,fun x => (h x).rescale _ (hr0 x),
    fun x => ?_,hr1,hm⟩
  rw [Matrix.mul_smul,hp,smul_zero]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.selection
