import StrongLambertEndpoint

noncomputable section
open Real Set
namespace Quantitative.Lambert

def radius (P a b : ℝ) := P*a/(4*b)
def ceiling (P x : ℝ) := P*(1-7.55*x)/(4*(1-8*P*x))

theorem bound_identity {P x : ℝ} (h : 8*P*x < 1) :
    (2+9*P-7.25*P^2)*x-2*P+8*ceiling P x = bound P x := by
  unfold ceiling bound lead rest q
  generalize he : 1-8*P*x = d
  have hd : 0 < d := by linarith
  field_simp
  rw [← he]
  ring

theorem radius_le {P x v w u : ℝ} (hP : 0 ≤ P) (h : Data x v w u)
    (hu : 8*P*x < 1) : Lambert.radius P (top v w u) (bot P v w u) ≤ ceiling P x := by
  have hh := (h.bot_bounds hP).1
  have hs : 0 ≤ 1-7.55*x := by linarith [h.small]
  exact div_le_div₀ (mul_nonneg hP hs) (mul_le_mul_of_nonneg_left h.top_bounds.2 hP)
    (by linarith) (by linarith)

theorem Endpoint.gain {P T L c v w u U : ℝ} (he : Endpoint T L c) (hp : T ≤ P)
    (h : Data (small P) v w u) (hw : U ≤ -2*small P-2*small P^2) :
    excess P (top v w u) (bot P v w u) (v-w) U ≤
      c*exp (-8*Lambert.radius P (top v w u) (bot P v w u)) := by
  let X := Lambert.radius P (top v w u) (bot P v w u)
  have hP : 0 ≤ P := by linarith [he.start]
  have hl := (px_decay he.start hp).trans_lt he.safe
  have hx := radius_le hP h hl
  have hb := h.bot_bounds hP
  have hh := excess_le hP h.pos h.small h.top_bounds.1
    (by linarith [hb.1] : 0 < bot P v w u) hb.2 h.diff hw
  let t := (2+9*P-7.25*P^2)*small P
  have hi : t-2*P ≤ bound T (small T)+ -8*X := by
    have hu := bound_le he.start hp le_rfl he.safe
    unfold X t
    linarith only [hu,hx,bound_identity hl]
  refine hh.trans ?_
  calc
    _ = 2*(t+1)*small P := by unfold t; ring
    _ ≤ 2*exp t*small P := by gcongr; exact h.pos; exact add_one_le_exp t
    _ = 2*exp (t-2*P) := by rw [small,mul_assoc,← exp_add]; ring_nf
    _ ≤ 2*exp (bound T (small T)+ -8*X) := by gcongr
    _ ≤ _ := by
      rw [exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right he.cost (exp_pos _).le

end Quantitative.Lambert
#print axioms Quantitative.Lambert.Endpoint.gain
