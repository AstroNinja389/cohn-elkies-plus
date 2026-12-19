import StrongLambertScale
import StrongLambertData

noncomputable section
open Real Set
namespace Quantitative.Lambert

def small (P : ℝ) := exp (-2*P)
def q (a b c P : ℝ) := a*P^2+b*P+c
def lead := q 8.75 (-6.1) 2
def rest := q 16 (-15.1) 0
def bound (P x : ℝ) :=
  lead P*x + rest P*x*(8*P*x/(1-8*P*x))

theorem small_pos (P : ℝ) : 0 < small P := exp_pos _

theorem poly_decay {a b c P T : ℝ} (h : T ≤ P) (h₁ : 0 ≤ q a b c T)
    (h₂ : 2*a*T+b ≤ 2*q a b c T) (h₃ : a ≤ 2*q a b c T) :
    q a b c P*small P ≤ q a b c T*small T := by
  have hh := quadratic_le_exp_of_nonneg (show 0 ≤ 2*(P-T) by linarith)
  have he : q a b c P ≤ q a b c T*exp (2*(P-T)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh h₁)
    have hl := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h)
    have hu := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (P-T))
    unfold q at hl hu ⊢
    linarith only [hl,hu]
  refine (mul_le_mul_of_nonneg_right he (small_pos P).le).trans_eq ?_
  rw [small,small,mul_assoc,← exp_add]
  ring_nf

theorem lead_pos {T : ℝ} (ht : 2 ≤ T) : 0 ≤ lead T := by unfold lead q; nlinarith
theorem rest_pos {T : ℝ} (ht : 2 ≤ T) : 0 ≤ rest T := by unfold rest q; nlinarith

theorem px_decay {P T : ℝ} (ht : 2 ≤ T) (hp : T ≤ P) :
    8*P*small P ≤ 8*T*small T := by
  have hh := poly_decay (a := 0) (b := 8) (c := 0) hp
    (by unfold q; linarith) (by unfold q; linarith) (by unfold q; linarith)
  simpa [q] using hh

theorem bound_le {P T x : ℝ} (ht : 2 ≤ T) (hp : T ≤ P) (hx : small T ≤ x)
    (hu : 8*T*x < 1) : bound P (small P) ≤ bound T x := by
  have h₀ : 0 < T := by linarith
  have h₁ : 0 < P := by linarith
  have h₂ := (px_decay ht hp).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hs := small_pos P
  have hl : lead P*small P ≤ lead T*x :=
    (poly_decay hp (lead_pos ht) (by unfold q; nlinarith) (by unfold q; nlinarith)).trans
      (mul_le_mul_of_nonneg_left hx (lead_pos ht))
  have hr : rest P*small P ≤ rest T*x :=
    (poly_decay hp (rest_pos ht) (by unfold q; nlinarith) (by unfold q; nlinarith)).trans
      (mul_le_mul_of_nonneg_left hx (rest_pos ht))
  have hd : 0 < 1-8*T*x := by linarith
  have hn : 0 ≤ rest P*small P := mul_nonneg (rest_pos (ht.trans hp)) hs.le
  have hx' := (small_pos T).trans_le hx
  have hh : 0 ≤ 8*T*x := by positivity
  have hq : 0 ≤ 8*P*small P/(1-8*P*small P) := div_nonneg (by positivity) (by linarith)
  exact add_le_add hl (mul_le_mul hr (div_le_div₀ hh h₂ hd (sub_le_sub_left h₂ _)) hq (hn.trans hr))

end Quantitative.Lambert
#print axioms Quantitative.Lambert.bound_le
