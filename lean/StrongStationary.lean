import StrongExponent

/-! Exact cancellation of the two squared radii in §6. The nonsingular
form of the expression from §3 works even if Y or Z vanishes. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

def widthAt (a r : ℝ) := π*(3+r)/(16*a*(1+r))
def alphaAt (a r : ℝ) := a*(2*r-1)*(1+r)/(r*(3+r))
def omegaAt (w r : ℝ) := log (4 * exp 1 * w / π) + log (r/(1+r))/2
def model (w r Y Z : ℝ) :=
  let v := (Y+Z) / (w*(1+r))
  omegaAt w r - 7/2 + Y/w + Z/(2*r*w) + 2*v - (5/2)*log v

def valueAt (a r : ℝ) :=
  log (8*a)/2 + log r/2 - (3/2)*log (1+r) + (7/2)*log ((3+r)/4)

variable {a r : ℝ}

theorem stationary (ha : 0 < a) (hr : 0 < r) :
    16*a/π = 2/(widthAt a r*(1+r)) + 1/widthAt a r ∧
    8*alphaAt a r/π = 1/widthAt a r - 1/(2*r*widthAt a r) := by
  unfold alphaAt widthAt
  have ht : 0 < 3+r := by positivity
  have hp : 0 < 1+r := by positivity
  constructor <;> field_simp <;> ring

private theorem omega_identity (ha : 0 < a) (hr : 0 < r) :
    omegaAt (widthAt a r) r = 1 + log ((3+r)/4) - log a +
      log r/2 - (3/2)*log (1+r) := by
  have he : 4 * exp 1 * widthAt a r / π = exp 1 * ((3+r)/4) / (a * (1+r)) := by
    unfold widthAt
    field_simp
    ring
  unfold omegaAt
  rw [he, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul ha.ne' (by positivity),
    log_div hr.ne' (by positivity), log_exp]
  ring

theorem cancellation (ha : 0 < a) (hr : 0 < r)
    {Y Z y : ℝ} (hy : 0 < y) (hx : Y + Z = π*y/(4*a)) :
    model (widthAt a r) r Y Z + 8*alphaAt a r/π * Z - penalty a y =
      valueAt a r := by
  have hw : 0 < widthAt a r := by unfold widthAt; positivity
  have hv : (Y+Z)/(widthAt a r*(1+r)) = y/((3+r)/4) := by
    rw [hx]
    unfold widthAt
    field_simp
    ring
  have hs : Y/widthAt a r + Z/(2*r*widthAt a r) +
      2*((Y+Z)/(widthAt a r*(1+r))) + 8*alphaAt a r/π * Z = 4*y := by
    rw [(stationary ha hr).2]
    calc
      _ = (2/(widthAt a r*(1+r)) + 1/widthAt a r)*(Y+Z) := by ring
      _ = _ := by rw [← (stationary ha hr).1, hx]; field_simp; ring
  have he : log (8*a) = 3*log 2 + log a := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_mul (by positivity) ha.ne', log_pow]
    norm_num
  unfold model penalty rate valueAt
  dsimp only
  rw [omega_identity ha hr, log_div hy.ne' (by positivity), log_mul (by positivity) ha.ne',
    he, hv, log_div hy.ne' (by positivity)]
  rw [hv] at hs
  linarith only [hs]

#print axioms stationary
#print axioms cancellation
end Quantitative.FourPoint
