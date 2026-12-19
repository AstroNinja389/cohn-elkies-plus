import StrongGramForms
import Mathlib.Tactic.FinCases

/-! Counting an arbitrary set of ordered quadruples at a fixed third
site. Duplicated first or second coordinates are retained only once in
the two projected lists. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset
open scoped RealInnerProductSpace
namespace Quantitative.Code

structure Legal {V χ : Type} [NormedAddCommGroup V] (v : χ → Fin 4 → V) : Prop where
  inj : Function.Injective v
  sep : ∀ i j k, v i k ≠ v j k → 1 ≤ ‖v i k - v j k‖^2

variable {χ : Type} [Fintype χ] {m : ℕ} {u : Coeff4}
  {p q x y z δ T : ℝ} {v : χ → Fin 4 → Space m}

theorem pinned_count (ht : UniformProjected m x y z δ T) (hu : u 3 = 1)
    (hd : 0 < δ) (hv : Legal v) (c : Space m) (hc : ∀ i, v i 2 = c)
    (hG : ∀ i, matrix (v i) ∈ neighborhood u p q x y z δ) :
    (Fintype.card χ : ℝ) ≤ exp (dim m*T) := by
  classical
  let I := Set.range fun i => v i 0
  let J := Set.range fun i => v i 1
  let X := fun a : I => a.val - p • c
  let Y := fun b : J => b.val - q • c
  let P (i : χ) : ↥I × ↥J := (⟨v i 0,i,rfl⟩,⟨v i 1,i,rfl⟩)
  let U := fun i => linear4 (v i) u
  have hh (i : χ) :
      |‖v i 0 - p • c‖^2-x| ≤ δ ∧ |‖v i 1 - q • c‖^2-y| ≤ δ ∧
      |⟪v i 0 - p • c,v i 1 - q • c⟫-z| ≤ δ ∧ ‖U i‖^2 ≤ 1/2+δ := by
    simpa only [neighborhood,Set.mem_ofPred_eq,form_matrix,linear_shift,hc,
      real_inner_self_eq_norm_sq,U] using hG i
  have sep {k : Fin 4} (r : ℝ) (i j : ↥(Set.range fun i => v i k)) (hne : i ≠ j) :
      1-δ ≤ ‖(i.val-r • c)-(j.val-r • c)‖^2 := by
    rw [sub_sub_sub_cancel_right]
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    obtain ⟨l,hl⟩ := i.property
    obtain ⟨n,hn⟩ := j.property
    rw [← hl,← hn] at hne' ⊢
    exact (sub_le_self 1 hd.le).trans (hv.sep l n k hne')
  apply ht X Y U P
  refine ⟨⟨?_,sep (k := 0) p⟩, ⟨?_,sep (k := 1) q⟩,fun i => (hh i).2.2.1,
    fun i => (hh i).2.2.2,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := i.property
    unfold X
    rw [← hj]
    exact (hh j).1
  · intro i
    obtain ⟨j,hj⟩ := i.property
    unfold Y
    rw [← hj]
    exact (hh j).2.1
  · intro i j hij hp
    have h₀ : v i 0 = v j 0 := congrArg (fun t : ↥I × ↥J => t.1.val) hp
    have h₁ : v i 1 = v j 1 := congrArg (fun t : ↥I × ↥J => t.2.val) hp
    have h₂ := (hc i).trans (hc j).symm
    have h₃ : v i 3 ≠ v j 3 := by
      intro he
      apply hij
      apply hv.inj
      funext k
      fin_cases k
      · exact h₀
      · exact h₁
      · exact h₂
      · exact he
    unfold U
    rw [linear_diff hu h₀ h₁ h₂]
    exact (sub_le_self 1 hd.le).trans (hv.sep i j 3 h₃)

end Quantitative.Code
#print axioms Quantitative.Code.pinned_count
