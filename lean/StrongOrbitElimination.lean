import StrongOrbitProjection

noncomputable section
open Real Matrix
namespace Quantitative.Orbit

variable {X G I J : Type} [TopologicalSpace X] {ρ : G → X → X} [Fintype J]

theorem regular_product {P : X → Matrix J J ℝ} {w : X → J → ℝ}
    (hP : ∀ i j, Regular ρ (fun x => P x i j))
    (hw : ∀ i, Regular ρ (fun x => w x i)) (i : J) :
    Regular ρ (fun x => (P x *ᵥ w x) i) :=
  Regular.sum Finset.univ (fun j x => P x i j * w x j) fun j _ => (hP i j).mul (hw j)

theorem regular_pivot {P : X → Matrix J J ℝ} {w : X → J → ℝ}
    (hP : ∀ i j, Regular ρ (fun x => P x i j))
    (hw : ∀ i, Regular ρ (fun x => w x i)) :
    Regular ρ (fun x => pivot (P x) (w x)) :=
  Regular.sum Finset.univ (fun j x => (P x *ᵥ w x) j * w x j)
    fun j _ => (regular_product hP hw j).mul (hw j)

theorem regular_remove {P : X → Matrix J J ℝ} {w : X → J → ℝ}
    (hP : ∀ i j, Regular ρ (fun x => P x i j))
    (hw : ∀ i, Regular ρ (fun x => w x i)) (i j : J) :
    Regular ρ (fun x => remove (P x) (w x) i j) :=
  ((regular_pivot hP hw).mul (hP i j)).sub
    ((regular_product hP hw i).mul (regular_product hP hw j))

/-- The resulting scaled projection can vanish at exceptional parameters.
Its trace divided by its scale is constant wherever the scale is nonzero. -/
theorem kernel [Nonempty X] (W : X → Matrix I J ℝ)
    (hw : ∀ i j, Regular ρ (fun x => W x i j)) (s : Finset I) :
    ∃ (P : X → Matrix J J ℝ) (c : X → ℝ) (k : ℝ),
      (∀ i j, Regular ρ (fun x => P x i j)) ∧ Regular ρ c ∧
      (∃ x, 0 < c x) ∧ (∀ x, Scaled (P x) (c x) k) ∧
      (∀ x i, i ∈ s → P x *ᵥ (W x i) = 0) ∧
      (∀ x v, (∀ i ∈ s, W x i ⬝ᵥ v = 0) → P x *ᵥ v = c x • v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,fun _ => 1,Fintype.card J,fun i j => Regular.const _,
      Regular.const _,⟨Classical.arbitrary X,one_pos⟩,fun x => ?_,by simp,by simp⟩
    exact ⟨transpose_one,by simp,by simp,zero_le_one⟩
  | @insert i s hi ih =>
    obtain ⟨P,c,k,hP,hc,hpos,h,hs,hk⟩ := ih
    by_cases hz : ∀ x, P x *ᵥ W x i = 0
    · refine ⟨P,c,k,hP,hc,hpos,h,?_,fun x v hv =>
        hk x v fun j hj => hv j (Finset.mem_insert_of_mem hj)⟩
      intro x j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hz x
      · exact hs x j hj
    push Not at hz
    obtain ⟨y,hy⟩ := hz
    let w := fun x => W x i
    refine ⟨fun x => remove (P x) (w x),fun x => pivot (P x) (w x) * c x,k-1,
      regular_remove (w := w) hP (hw i),(regular_pivot (w := w) hP (hw i)).mul hc,
      ⟨y,(h y).pivot_pos hy⟩,fun x => (h x).eliminate _,?_,?_⟩
    · intro x j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact remove_self _ _
      · exact (h x).remove_zero _ _ (hs x j hj)
    · intro x v hv
      exact (h x).remove_keep _ _ (hk x v fun j hj => hv j (Finset.mem_insert_of_mem hj))
        (hv i (Finset.mem_insert_self _ _))

end Quantitative.Orbit
#print axioms Quantitative.Orbit.kernel
