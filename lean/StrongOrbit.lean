import StrongSurface

/-! Continuous functions whose translates span a finite dimensional space. -/
noncomputable section
open Set Submodule
namespace Quantitative.Orbit

variable {X G : Type} [TopologicalSpace X] {ρ : G → X → X} {f g : X → ℝ}

def space (ρ : G → X → X) (f : X → ℝ) :=
  span ℝ (range fun R => f ∘ ρ R)

structure Regular (ρ : G → X → X) (f : X → ℝ) : Prop where
  cont : Continuous f
  fg : (space ρ f).FG

omit [TopologicalSpace X] in
theorem mem (ρ : G → X → X) (f : X → ℝ) (R : G) : f ∘ ρ R ∈ space ρ f :=
  subset_span (mem_range_self R)

theorem Regular.const (c : ℝ) : Regular ρ (fun _ => c) := by
  refine ⟨continuous_const, (fg_span (R := ℝ)
    (finite_singleton (fun _ : X => c))).of_le (span_le.mpr ?_)⟩
  rintro _ ⟨R,rfl⟩
  exact subset_span (mem_singleton _)

theorem Regular.add (hf : Regular ρ f) (hg : Regular ρ g) :
    Regular ρ (fun x => f x+g x) := by
  refine ⟨hf.cont.add hg.cont,(hf.fg.sup hg.fg).of_le (span_le.mpr ?_)⟩
  rintro _ ⟨R,rfl⟩
  exact add_mem_sup (mem ρ f R) (mem ρ g R)

theorem Regular.mul (hf : Regular ρ f) (hg : Regular ρ g) :
    Regular ρ (fun x => f x*g x) := by
  refine ⟨hf.cont.mul hg.cont,(hf.fg.mul hg.fg).of_le (span_le.mpr ?_)⟩
  rintro _ ⟨R,rfl⟩
  exact mul_mem_mul (mem ρ f R) (mem ρ g R)

theorem Regular.sub (hf : Regular ρ f) (hg : Regular ρ g) :
    Regular ρ (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Regular.const (-1)).mul hg)

theorem Regular.pow (hf : Regular ρ f) (n : ℕ) :
    Regular ρ (fun x => f x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Regular.const (ρ := ρ) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Regular.sum {ι : Type} (s : Finset ι) (h : ι → X → ℝ)
    (hh : ∀ i ∈ s, Regular ρ (h i)) : Regular ρ (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (ρ := ρ) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self _ _)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

end Quantitative.Orbit
#print axioms Quantitative.Orbit.Regular.mul
#print axioms Quantitative.Orbit.Regular.sum
