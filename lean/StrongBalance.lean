import StrongAlternative

/-! Relabeling is done at the limiting Gram matrix. A single
neighborhood and one pinned position suffice for the whole family. -/
noncomputable section
open Real Quantitative.Angle Quantitative.FourPoint Filter Topology
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Counts.permute {T : ℝ} (v : Fin 4 → V) (σ : Equiv.Perm (Fin 4))
    (h : Counts (matrix (v ∘ σ)) T) : Counts (matrix v) T := by
  obtain ⟨k,s,hs,hh⟩ := h
  let f (g : Gram4) : Gram4 := fun i j => g (σ i) (σ j)
  have hc : Continuous f := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply _).comp (continuous_apply _)
  have hσ : matrix (v ∘ σ) = f (matrix v) := rfl
  rw [hσ] at hs
  have ht : f ⁻¹' s ∈ 𝓝 (matrix v) := (hc.tendsto (matrix v)) hs
  refine ⟨σ k,_,ht,?_⟩
  filter_upwards [hh] with m hm
  intro I _ X hx hg
  have he : Legal (fun i => X i ∘ σ) := by
    refine ⟨?_,fun i j l => hx.sep i j (σ l)⟩
    intro i j hij
    apply hx.inj
    funext l
    simpa using congrFun hij (σ.symm l)
  have hg' (i : I) : matrix (X i ∘ σ) ∈ s := by
    change f (matrix (X i)) ∈ s
    exact hg i
  have h₀ : distinctSites (fun i => X i ∘ σ) k = distinctSites X (σ k) := rfl
  rw [← h₀]
  exact hm (fun i => X i ∘ σ) he hg'

structure Balanced (u v c d : V) (Y Z H : ℝ) : Prop where
  center : ‖u‖^2 = Z
  half : ‖v‖^2 = Y
  orthogonal : ⟪u,v⟫ = 0
  third : ‖c‖^2 = Y+Z
  fourth : ‖d‖^2 = Y+Z
  difference : ‖c-d‖^2 = 4*Y
  error : ‖c+d-(2:ℝ) • u‖^2 = 4*H
  average : ⟪c,u⟫ + ⟪d,u⟫ = 2*Z-H
  nonzero : 0 < Y+Z

variable {u v c d : V} {Y Z H T : ℝ}

theorem Balanced.swap (h : Balanced u v c d Y Z H) :
    Balanced u v d c Y Z H :=
  ⟨h.center,h.half,h.orthogonal,h.fourth,h.third,by rw [norm_sub_rev,h.difference],
    by rw [add_comm d c,h.error], by rw [add_comm,h.average],h.nonzero⟩

theorem Balanced.order_first (h : Balanced u v c d Y Z H)
    (hc : Z-H/2 ≤ ⟪c,u⟫)
    (hk : ∀ a b x y : V, Ordered a b x y Y Z H → Counts (matrix (four a b x y)) T) :
    Counts (matrix (four u v c d)) T := by
  rcases le_total 0 (⟪c,u⟫*⟪c,v⟫) with h₁ | h₁
  · exact hk _ _ _ _ ⟨h.center,h.half,h.orthogonal,h.third,h.difference,h.error,
      hc,h₁,h.nonzero⟩
  · have ho : Ordered u (-v) c d Y Z H :=
      ⟨h.center,by rw [norm_neg,h.half],by rw [inner_neg_right,h.orthogonal,neg_zero],
        h.third,h.difference,h.error,hc,by rw [inner_neg_right,mul_neg]; linarith,h.nonzero⟩
    apply Counts.permute _ (Equiv.swap 0 1)
    have he : four u v c d ∘ Equiv.swap 0 1 = four u (-v) c d := by
      funext i
      fin_cases i
      · change u-v = u + -v; exact sub_eq_add_neg _ _
      · change u+v = u - -v; rw [sub_neg_eq_add]
      · rfl
      · rfl
    rw [he]
    exact hk _ _ _ _ ho

theorem Balanced.order (h : Balanced u v c d Y Z H)
    (hk : ∀ a b x y : V, Ordered a b x y Y Z H → Counts (matrix (four a b x y)) T) :
    Counts (matrix (four u v c d)) T := by
  by_cases hc : Z-H/2 ≤ ⟪c,u⟫
  · exact h.order_first hc hk
  apply Counts.permute _ (Equiv.swap 2 3)
  have he : four u v c d ∘ Equiv.swap 2 3 = four u v d c := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact h.swap.order_first (by linarith [h.average]) hk

end Quantitative.Code
#print axioms Quantitative.Code.Counts.permute
#print axioms Quantitative.Code.Balanced.order
