import StrongPolarCap
import StrongCodeLimit

/-! Uniform subexponential growth for lists whose largest inner product
approaches zero. Padding by one coordinate lets us use the odd-dimensional
strip estimate without any regularity hypotheses on the list. -/
noncomputable section
open Real MeasureTheory Module Filter
open scoped RealInnerProductSpace
namespace Quantitative.Code

abbrev Enlarged (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+4+1))
def pad {m : ℕ} (x : Space m) : Enlarged m :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.ofLp)

theorem pad_inner {m : ℕ} (x y : Space m) : ⟪pad x,pad y⟫ = ⟪x,y⟫ := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply x y]
  simp [pad]

def padDirection {m : ℕ} (x : Directions m) : UnitSphere (Enlarged m) :=
  ⟨pad x, mem_sphere_zero_iff_norm.mpr (by
    have hh := pad_inner (x:Space m) x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hh)⟩

theorem right_finite {m : ℕ} {ι : Type} [Fintype ι] (x : ι → Directions m)
    {r : ℝ} (hr : 0 < r) (hs : 2*r < 1) (hx : Separated dot (r^2/2) x) :
    (Fintype.card ι : ℝ) * (1-(2*r)^2)^(m+1) ≤ 32/r^3 := by
  have he (i j : ι) : dot (padDirection (x i)) (padDirection (x j)) = dot (x i) (x j) :=
    pad_inner _ _
  apply polar_bound (V := Enlarged m) (m := m+1) _ (fun i => padDirection (x i)) hr hs
  · exact ⟨fun i => (he i i).trans (hx.diag i),
      fun i j h => (he i j).trans_le (hx.off i j h)⟩
  · rw [finrank_euclideanSpace_fin]; omega

def SizeBound (m : ℕ) (s η : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → Directions m), Separated dot s x →
    (Fintype.card ι : ℝ) ≤ exp (dim m * η)

theorem right_angle {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, SizeBound m a η := by
  have h₀ : 0 < 1-exp (-η) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  let r := √(1-exp (-η))/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : 1-(2*r)^2 = exp (-η) := by
    unfold r
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sq_sqrt h₀.le]
    ring
  have hs : 2*r < 1 := by nlinarith [exp_pos (-η)]
  refine ⟨r^2/2, by positivity, ?_⟩
  filter_upwards [absorb (32/r^3) (show 0 < η/2 by positivity)] with m hm
  intro ι _ x hx
  have h₁ := right_finite x hr hs hx
  rw [hr', ← exp_natCast_mul] at h₁
  apply le_of_mul_le_mul_right _ (exp_pos (((m+1:ℕ):ℝ)* -η))
  refine h₁.trans (le_trans ?_ (hm.trans ?_))
  · exact le_mul_of_one_le_right (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  · rw [← exp_add,exp_le_exp, Nat.cast_add, Nat.cast_one]
    unfold dim
    linarith

end Quantitative.Code
#print axioms Quantitative.Code.right_finite
#print axioms Quantitative.Code.right_angle
