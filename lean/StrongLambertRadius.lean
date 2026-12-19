import StrongLambertV
import StrongLambertU
import StrongLambertCost

noncomputable section
open Real Set
namespace Quantitative.Lambert

def numerator (P : ℝ) := top (V (small P)) (V (small P^2)) (V (small P^4))
def denominator (P : ℝ) := bot P (V (small P)) (V (small P^2)) (V (small P^4))
def X (P : ℝ) := radius P (numerator P) (denominator P)
def G (P : ℝ) := excess P (numerator P) (denominator P)
  (V (small P)-V (small P^2)) (2*U (small P)-U (small P^2))

theorem numerator_pos {P : ℝ} (hp : 2 ≤ P) : 0.8 ≤ numerator P := by
  have hh := small_range hp
  unfold numerator
  linarith only [hh,(data (small_pos P).le hh).top_bounds.1,sq_nonneg (small P)]

theorem denominator_bounds {P : ℝ} (hp : 2 ≤ P) : 0 < denominator P ∧ denominator P ≤ 1 := by
  have hh := small_range hp
  have he := small_pos P
  have ht := (data he.le hh).bot_bounds (by linarith : 0 ≤ P)
  have hl := (px_decay le_rfl hp).trans_lt start_0.safe
  unfold denominator
  constructor
  · linarith [ht.1]
  linarith only [ht.2,mul_nonneg (show 0 ≤ P by linarith)
    (show 0 ≤ small P-2.1*small P^2 by nlinarith)]

theorem radius_lower {P : ℝ} (hp : 2 ≤ P) : P/5 ≤ X P := by
  have hd := denominator_bounds hp
  have hh : 0 ≤ P := by linarith
  rw [X,radius,le_div_iff₀ (by linarith [hd.1])]
  linarith only [mul_le_mul_of_nonneg_left (numerator_pos hp) hh,
    mul_le_mul_of_nonneg_left hd.2 hh]

theorem Endpoint.below {T L c : ℝ} (he : Endpoint T L c) : X T < L :=
  (radius_le (by linarith [he.start] : 0 ≤ T)
    (data (small_pos T).le (small_range he.start)) he.safe).trans_lt he.radius

theorem Endpoint.rate {P T L c : ℝ} (he : Endpoint T L c) (hp : T ≤ P) :
    G P ≤ c*exp (-8*X P) := by
  have hh := small_range (he.start.trans hp)
  exact he.gain hp (data (small_pos P).le hh) (U_range (small_pos P).le (by linarith))

end Quantitative.Lambert
#print axioms Quantitative.Lambert.Endpoint.below
#print axioms Quantitative.Lambert.Endpoint.rate
#print axioms Quantitative.Lambert.radius_lower
