import StrongRealTheta
import StrongGeometricTheta

noncomputable section
open Real Filter
namespace Quantitative.FourPoint

theorem choose_mesh {a L R ε η : ℝ} (ha : 0 < a) (he : 0 < ε) (hη : 0 < η)
    (hl : 0 < L) (hl' : L < 1) (hr : 0 < R) (hr' : R ≤ 1) :
    ∃ M : Mesh, M.left = L ∧ M.right = R ∧ 5/(2*(M.N:ℝ)) ≤ η/4 ∧
      ∀ b : ℝ, a ≤ b → π/(4*b) * (1/(M.N:ℝ)) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (10/η) (π/(4*a)/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have hn : (0:ℝ) < N := lt_trans (by positivity) h₁
  refine ⟨⟨N,by exact_mod_cast hn,L,R,hl,hr,hl',hr'⟩,rfl,rfl,?_,?_⟩
  · change 5/(2*(N:ℝ)) ≤ η/4
    rw [div_lt_iff₀ hη] at h₁
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro b hb
    change π/(4*b)*(1/(N:ℝ)) ≤ ε
    rw [div_lt_iff₀ he] at h₂
    rw [← div_eq_mul_one_div,div_le_iff₀ hn]
    exact (div_le_div_of_nonneg_left pi_pos.le (by positivity : 0 < 4*a) (by linarith)).trans
      (by linarith)

theorem real_factor {p : Cell} {a L R η l : ℝ} (hl : 0 < l) (ha : l ≤ a)
    (hu : a ≤ 1-L) (hr : R ≤ 1) (hη : 0 < η)
    (h : ∀ b : ℝ, l/2 ≤ b → b ≤ 1 →
      b^(p.dim/2 : ℝ) * ((p.gaussianSum b).re-1) ≤ exp (p.dim*(η/8))) :
    ∀ y : ℝ, 1-L ≤ y → y ≤ 1+R →
    (a/y) ^ (p.dim/2 : ℝ) * (p.gaussianSum (↑(a/y))).re ≤ 2*exp (p.dim*(η/8)) := by
  intro y hy hy'
  have hy₀ : 0 < y := by linarith
  have h₁ : l/2 ≤ a/y := by rw [le_div_iff₀ hy₀]; nlinarith
  have h₂ : a/y ≤ 1 := (div_le_one hy₀).mpr (hu.trans hy)
  have he : (a/y)^(p.dim/2 : ℝ) ≤ 1 := rpow_le_one (by linarith) h₂ (by positivity)
  have hh : 1 ≤ exp (p.dim*(η/8)) := one_le_exp_iff.mpr (by positivity)
  linarith only [he,hh,h _ h₁ h₂]

theorem theta_loss {d η H B C : ℝ} (hd : 0 ≤ d) (he : 0 < η) (hc : 0 ≤ C)
    (h : 4*C+1 ≤ exp (d*(η/4))) :
    2*C*(2*exp (d*(η/8))) * exp (d/2*(B+η/4)) + exp (d/2*H) ≤
      exp (d/2*(max B H + η)) := by
  let E := exp (d/2*(max B H + η/2))
  have h₁ : exp (d*(η/8))*exp (d/2*(B+η/4)) ≤ E := by
    unfold E
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left B H) hd]
  have h₂ : exp (d/2*H) ≤ E := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [le_max_right B H]) (by positivity))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ E by unfold E; positivity)
  have hi : exp (d*(η/4))*E = exp (d/2*(max B H + η)) := by
    unfold E
    rw [← exp_add]
    congr 1
    ring
  rw [hi] at hh
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left h₁ hc]

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.choose_mesh
#print axioms Quantitative.FourPoint.real_factor
#print axioms Quantitative.FourPoint.theta_loss
