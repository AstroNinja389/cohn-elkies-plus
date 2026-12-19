import StrongKernel
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A symmetric smoothing of a finite-rank Gram kernel acts on its
feature space. No spectral decomposition on the sphere is needed. -/
noncomputable section
open Submodule Module Finset
namespace Quantitative.Code

variable {S V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p q : S → V}

theorem extend_pairing (hp : span ℝ (Set.range p) = ⊤)
    (hs : ∀ x y, inner ℝ (q x) (p y) = inner ℝ (p x) (q y)) :
    ∃ T : V →ₗ[ℝ] V, T.IsSymmetric ∧ ∀ x, T (p x) = q x := by
  have full (v : V) : v ∈ span ℝ (Set.range p) := hp.symm ▸ mem_top
  have unique (v w : V) (h : ∀ x, inner ℝ v (p x) = inner ℝ w (p x)) : v = w := by
    have hu (z : V) : inner ℝ v z = inner ℝ w z := by
      induction (full z) using span_induction with
      | mem z hz => obtain ⟨x,rfl⟩ := hz; exact h x
      | zero => simp
      | add u z _ _ h₁ h₂ => rw [inner_add_right, inner_add_right, h₁, h₂]
      | smul a z _ h₁ => rw [real_inner_smul_right, real_inner_smul_right, h₁]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, hu, sub_self]
  have lift (v : V) : ∃ w, ∀ x, inner ℝ w (p x) = inner ℝ v (q x) := by
    induction (full v) using span_induction with
    | mem u hu => obtain ⟨x,rfl⟩ := hu; exact ⟨q x, hs x⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ h₁ h₂ =>
      obtain ⟨y,hy⟩ := h₁
      obtain ⟨z,hz⟩ := h₂
      exact ⟨y+z, fun x => by rw [inner_add_left, inner_add_left, hy, hz]⟩
    | smul a u _ h =>
      obtain ⟨y,hy⟩ := h
      exact ⟨a • y, fun x => by rw [real_inner_smul_left, real_inner_smul_left, hy]⟩
  let f := fun v => (lift v).choose
  have hf (v : V) (x : S) : inner ℝ (f v) (p x) = inner ℝ v (q x) :=
    (lift v).choose_spec x
  let T : V →ₗ[ℝ] V := {
    toFun := f
    map_add' := fun u v => unique _ _ fun x => by
      rw [hf, inner_add_left, inner_add_left, hf, hf]
    map_smul' := fun a v => unique _ _ fun x => by
      rw [hf, real_inner_smul_left, real_inner_smul_left, hf]; rfl }
  have ht (x : S) : T (p x) = q x := unique _ _ fun y =>
    (hf (p x) y).trans (hs x y).symm
  refine ⟨T, ?_, ht⟩
  intro u v
  induction (full v) using span_induction with
  | mem z hz => obtain ⟨x,rfl⟩ := hz; rw [ht]; exact hf _ _
  | zero => simp
  | add v w _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  | smul a v _ h => rw [map_smul, real_inner_smul_right, real_inner_smul_right, h]

variable [FiniteDimensional ℝ V]

theorem spectral_bounds {T : V →ₗ[ℝ] V} (hs : T.IsSymmetric)
    (he : ∀ v : V, v ≠ 0 → ∀ r : ℝ, T v = r • v → 0 ≤ r ∧ r ≤ 1) (u : V) :
    0 ≤ inner ℝ u (T u) ∧ inner ℝ u (T u) ≤ inner ℝ u u := by
  let e := hs.eigenvectorBasis rfl
  let r := hs.eigenvalues rfl
  have h (i : Fin (finrank ℝ V)) :
      0 ≤ inner ℝ u (e i) * inner ℝ (e i) (T u) ∧
      inner ℝ u (e i) * inner ℝ (e i) (T u) ≤ inner ℝ u (e i) * inner ℝ (e i) u := by
    have hi : T (e i) = r i • e i := hs.apply_eigenvectorBasis rfl i
    obtain ⟨h₁,h₂⟩ := he (e i) (hs.hasEigenvector_eigenvectorBasis rfl i).2 (r i) hi
    rw [← hs (e i) u, hi, real_inner_smul_left, real_inner_comm (e i) u, ← mul_assoc,
      mul_comm _ (r i), mul_assoc]
    have hn := mul_self_nonneg (inner ℝ (e i) u)
    exact ⟨mul_nonneg h₁ hn, mul_le_of_le_one_left hn h₂⟩
  rw [← e.sum_inner_mul_inner u (T u), ← e.sum_inner_mul_inner u u]
  exact ⟨sum_nonneg fun i _ => (h i).1, sum_le_sum fun i _ => (h i).2⟩

end Quantitative.Code
#print axioms Quantitative.Code.extend_pairing
#print axioms Quantitative.Code.spectral_bounds
