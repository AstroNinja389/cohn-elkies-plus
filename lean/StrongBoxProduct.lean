import StrongBoxShift

noncomputable section
open Real Set Quantitative.Central Quantitative.FourPoint
namespace Quantitative.Rectangle

def product (a r x b q h : ℝ) :=
  x^2/b^4*h^2*q*(8*a)*r/(1+r)^3*((3+r)/4)^7

theorem product_pos {a r x b q h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) (hb : 0 < b) (hq : 0 < q) (hh : 0 < h) :
    0 < product a r x b q h := by unfold product; positivity

theorem log_product {a r x b q h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) (hb : 0 < b) (hq : 0 < q) (hh : 0 < h) :
    log (product a r x b q h)/4 =
      log x/2-log b+log h/2+log q/4+valueAt a r/2 := by
  unfold product
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) hr.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) hq.ne',log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_pow]
  unfold valueAt
  push_cast
  ring

def allowance (s a r T : ℝ) :=
  4*(-1e-6*T-ceiling s (1/2)-Code.incidenceLoss a r/2)

def test (s a r b q h T : ℝ) : Prop :=
  let p := allowance s a r T
  0 ≤ p ∧ product a r (d s (1/2)/s^2) b q h ≤ 1+p+p^2/2

theorem test_log {s a r q h T : ℝ} (hs : s ∈ span) (ha : 0 < a) (hr : 0 < r)
    (hq : 0 < q) (hh : 0 < h)
    (ht : test s a r (1-part s (1/2)) q h T) :
    estimate s (1/2)+log h/2 + (log q/4+(valueAt a r+Code.incidenceLoss a r)/2) ≤
      1e-6*(-T) := by
  have hp := span_pos hs
  have hb : 0 < 1-part s (1/2) := by
    linarith [(part_range hs (by norm_num [depths] : (1/2:ℝ) ∈ depths)).2]
  have hx := div_pos (d_pos hs (1/2)) (sq_pos_of_pos hp)
  have he := (log_le_iff_le_exp (product_pos ha hr hx hb hq hh)).mpr
    (ht.2.trans (quadratic_le_exp_of_nonneg ht.1))
  have hl := log_product ha hr hx hb hq hh
  unfold allowance at he
  unfold estimate
  linarith only [he,hl]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.log_product
#print axioms Quantitative.Rectangle.test_log
