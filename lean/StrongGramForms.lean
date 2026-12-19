import StrongUniform

/-! A neighborhood of any limiting Gram matrix. All residual translations
use fixed coefficients throughout that neighborhood. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset
open scoped RealInnerProductSpace
namespace Quantitative.Code

abbrev Gram4 := Fin 4 → Fin 4 → ℝ
abbrev Coeff4 := Fin 4 → ℝ

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def matrix (v : Fin 4 → V) : Gram4 := fun i j => ⟪v i,v j⟫

def linear4 (v : Fin 4 → V) (u : Coeff4) : V := ∑ i, u i • v i

def form (G : Gram4) (u w : Coeff4) : ℝ := ∑ i, ∑ j, u i * w j * G i j

theorem form_matrix (v : Fin 4 → V) (u w : Coeff4) :
    form (matrix v) u w = ⟪linear4 v u,linear4 v w⟫ := by
  unfold linear4
  rw [sum_inner]
  simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right]
  unfold form matrix
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_cont (u w : Coeff4) : Continuous (fun G => form G u w) := by
  unfold form
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ?_
  exact (continuous_apply j).comp (continuous_apply i)

def shift (i : Fin 4) (p : ℝ) : Coeff4 :=
  fun j => (if i = j then 1 else 0) - (if 2 = j then p else 0)

theorem linear_shift (v : Fin 4 → V) (i : Fin 4) (p : ℝ) :
    linear4 v (shift i p) = v i - p • v 2 := by
  simp [linear4, shift, sub_smul,ite_smul,sum_sub_distrib]

theorem form_shift (G : Gram4) (i j : Fin 4) (p q : ℝ) :
    form G (shift i p) (shift j q) =
      G i j - p*G 2 j - q*G i 2 + p*q*G 2 2 := by
  unfold form shift
  simp only [sub_mul,mul_sub,sum_sub_distrib,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,sum_ite_eq,mem_univ,ite_true]
  ring

theorem linear_diff {v w : Fin 4 → V} {u : Coeff4} (hu : u 3 = 1)
    (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) (h₂ : v 2 = w 2) :
    linear4 v u - linear4 w u = v 3 - w 3 := by
  simp [linear4, Fin.sum_univ_succ, hu, h₀,h₁,h₂]

def neighborhood (u : Coeff4) (p q x y z δ : ℝ) : Set Gram4 :=
  {G | |form G (shift 0 p) (shift 0 p)-x| ≤ δ ∧
       |form G (shift 1 q) (shift 1 q)-y| ≤ δ ∧
       |form G (shift 0 p) (shift 1 q)-z| ≤ δ ∧
       form G u u ≤ 1/2+δ}

theorem gram_nhds {G : Gram4} {u : Coeff4} {p q x y z δ : ℝ} (hd : 0 < δ)
    (hx : form G (shift 0 p) (shift 0 p) = x)
    (hy : form G (shift 1 q) (shift 1 q) = y)
    (hz : form G (shift 0 p) (shift 1 q) = z)
    (hu : form G u u ≤ 1/2) :
    neighborhood u p q x y z δ ∈ 𝓝 G := by
  have hh (v w : Coeff4) : ∀ᶠ g in 𝓝 G,
      |form g v w - form G v w| < δ := by
    have h : ∀ᶠ g in 𝓝 G, form g v w ∈ Metric.ball (form G v w) δ :=
      (form_cont v w).continuousAt (Metric.ball_mem_nhds (form G v w) hd)
    simpa only [Metric.mem_ball, Real.dist_eq] using h
  change ∀ᶠ g in 𝓝 G, g ∈ neighborhood u p q x y z δ
  filter_upwards [hh (shift 0 p) (shift 0 p),hh (shift 1 q) (shift 1 q),
    hh (shift 0 p) (shift 1 q),hh u u] with g h₁ h₂ h₃ h₄
  rw [hx] at h₁
  rw [hy] at h₂
  rw [hz] at h₃
  exact ⟨h₁.le,h₂.le,h₃.le,by linarith [(abs_lt.mp h₄).2]⟩

end Quantitative.Code
#print axioms Quantitative.Code.form_matrix
#print axioms Quantitative.Code.form_shift
#print axioms Quantitative.Code.linear_diff
#print axioms Quantitative.Code.gram_nhds
