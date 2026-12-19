import StrongCodeLimit

/-! The one-list form of (3) retains the actual list size. The
asymptotic threshold is uniform in the incidence angle. -/
noncomputable section
open Real MeasureTheory Filter Module
namespace Quantitative.Code

def oneFactor (a γ : ℝ) :=
  40*(80*(1-a)/γ^2 + 1 + 1/a)/γ

variable {a γ D c F : ℝ} {m : ℕ}

theorem one_list {I : Type} [Fintype I] {f : ℝ → ℝ}
    (p : Input (probability (Space m)) dot f a γ D) (hd : 0 ≤ D)
    (x : I → Directions m) (hx : Separated dot a x) (hc : 0 ≤ c) (hu : c ≤ a) :
    (incidences dot x x c : ℝ) ≤
      Fintype.card I * (oneFactor a γ * (m+1 : ℝ)^2 * D * (1-c^2)^m) := by
  have ha := p.positive
  have ha' := p.strict
  have hg := p.bound.gap
  have h₀ : 0 < 1-a := by linarith
  have ht : 0 < 1-c^2 := by nlinarith
  have hh := (sphere_incidence (m := m) finrank_euclideanSpace_fin p p hc hu hu hx hx).1
  rw [min_self,← sq] at hh
  have hl : loss m a γ D ≤ (m+1 : ℝ)*(80*(1-a)/γ^2+1+1/a)*D := by
    have he : (m+1 : ℝ)*(80*(1-a)/γ^2+1+1/a)*D =
        loss m a γ D + m*(1+1/a)*D := by
      unfold loss cost factor coeff rate
      field_simp
      ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hn : 0 ≤ loss m a γ D := by unfold loss cost factor coeff rate; positivity
  have hp : 0 < threshold m c (coeff m) γ := by unfold threshold coeff; positivity
  apply le_of_mul_le_mul_right _ hp
  refine (le_of_sq_le_sq hh (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq ?_
  unfold oneFactor threshold coeff
  field_simp
  ring

def ListBound (m : ℕ) (A a T : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Directions m), Separated dot A x →
    ∀ c : ℝ, 0 ≤ c → c ≤ a → (incidences dot x x c : ℝ) ≤
      Fintype.card I * exp (dim m * (T+log (1-c^2)/2))

theorem list_rate (p : KernelRate a F) (ha : a < 1) (ha₀ : 0 ≤ a)
    {η : ℝ} (hη : 0 < η) :
    ∃ A, a < A ∧ ∀ᶠ m : ℕ in atTop, ListBound m A a (F+η) := by
  obtain ⟨A,γ,hA,hg,he⟩ := p (η/2) (by positivity)
  refine ⟨A,hA,?_⟩
  let C := oneFactor A γ * exp (-(2*log (1-a^2)))
  filter_upwards [he,absorb C (show 0 < η/2 by positivity)] with m hm ht
  obtain ⟨f,hf⟩ := hm
  intro I _ x hx c hc hu
  have h₁ : 0 < 1-c^2 := by nlinarith
  have h₂ : 0 < 1-a^2 := by nlinarith
  have h₃ : 0 < oneFactor A γ := by
    have := hf.positive
    have hh := sub_pos.mpr hf.strict
    unfold oneFactor
    positivity
  refine (one_list hf (exp_pos _).le x hx hc (hu.trans hA.le)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hs : oneFactor A γ * exp (-(2*log (1-c^2))) * (m+1 : ℝ)^2 ≤ exp (dim m*(η/2)) := by
    refine le_trans ?_ ht
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ h₃.le
    apply exp_le_exp.mpr
    linarith only [log_le_log h₂ (show 1-a^2 ≤ 1-c^2 by nlinarith)]
  have hh : (1-c^2)^m = exp (-(2*log (1-c^2))) * exp (dim m*(log (1-c^2)/2)) := by
    rw [← exp_add, show -(2*log (1-c^2))+dim m*(log (1-c^2)/2) =
      m*log (1-c^2) by unfold dim; ring,exp_natCast_mul,exp_log h₁]
  rw [hh]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hs
    (show 0 ≤ exp (dim m*(F+η/2))*exp (dim m*(log (1-c^2)/2)) by positivity)).trans_eq ?_)
  · ring
  · rw [← exp_add,← exp_add]; congr 1; ring

end Quantitative.Code
#print axioms Quantitative.Code.one_list
#print axioms Quantitative.Code.list_rate
