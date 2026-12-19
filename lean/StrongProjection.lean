import StrongAngle

/-! Exact projection identities in §3. With U=(a+b)/2 and W=(a-b)/2,
C and D are the inner products of c with U and W. The hypotheses here
use the limiting equal-radius Gram data. -/
noncomputable section
open Real
namespace Quantitative.Angle

def reference (r w : ℝ) := w*(1+2*r)/(1+r)
def rho (r : ℝ) := 1/(1+2*r)
def diagonal (x C D : ℝ) := x-(C+D)^2/x
def mixed (Y Z C D : ℝ) := Z-Y-(C^2-D^2)/(Y+Z)
def residual (Y Z C D : ℝ) := Y+Z-C^2/Z-D^2/Y
def ratio (Y Z r w : ℝ) := (Y+Z)/(w*(1+r))

variable {r w Y Z : ℝ}

theorem reference_bounds (hw : 0.75 ≤ w) (hr : 0.92 ≤ r) (hr' : r ≤ 1) :
    71/64 ≤ reference r w ∧ 1/3 ≤ rho r ∧ rho r ≤ 25/71 := by
  have hp : 0 < 1+r := by linarith
  have hp' : 0 < 1+2*r := by linarith
  unfold reference rho
  rw [le_div_iff₀ hp, le_div_iff₀ hp', div_le_iff₀ hp']
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith

theorem det_eq (hY : 0 < Y) (hZ : 0 < Z) (C D : ℝ) :
    diagonal (Y+Z) C D * diagonal (Y+Z) C (-D) - mixed Y Z C D ^ 2 =
      4 * Y * Z * residual Y Z C D / (Y+Z) := by
  unfold diagonal mixed residual
  have hx := add_pos hY hZ
  field_simp
  ring

theorem reference_det (hr : 0 < r) (hw : 0 < w) :
    reference r w ^ 2 * (1-rho r ^ 2) = 4*r*w^2/(1+r) := by
  unfold reference rho
  have hp : 0 < 1+r := by positivity
  have hp' : 0 < 1+2*r := by positivity
  field_simp
  ring

theorem det_ratio (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hw : 0 < w)
    (C D : ℝ) :
    (diagonal (Y+Z) C D/reference r w * (diagonal (Y+Z) C (-D)/reference r w) -
        (mixed Y Z C D / reference r w)^2) / (1-rho r ^ 2) =
      (Z/(r*w) * (Y/w) * (residual Y Z C D/w)) / ratio Y Z r w := by
  rw [div_mul_div_comm, ← sq, div_pow, ← sub_div, div_div, reference_det hr hw,
    det_eq hY hZ]
  unfold ratio
  have hp : 0 < 1+r := by positivity
  have hx := add_pos hY hZ
  field_simp


def trace (Y Z C D r w : ℝ) :=
  (diagonal (Y+Z) C D / reference r w + diagonal (Y+Z) C (-D) / reference r w +
    2 * rho r * (mixed Y Z C D / reference r w)) / (1 - rho r ^ 2)

theorem trace_eq (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hw : 0 < w)
    (C D : ℝ) :
    trace Y Z C D r w = (Z-C^2/(Y+Z))*(1+r)/(r*w) + (Y-D^2/(Y+Z))/w := by
  have hp : 0 < 1+r := by positivity
  have hp' : 0 < 1+2*r := by positivity
  have hx := add_pos hY hZ
  have he : 1 - rho r ^ 2 = 4*r*(1+r)/(1+2*r)^2 := by
    unfold rho
    field_simp
    ring
  unfold trace
  rw [he]
  unfold diagonal mixed reference rho
  field_simp
  ring

theorem trace_bound (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hw : 0 < w)
    (C D H : ℝ) (hc : Z-H/2 ≤ C) :
    trace Y Z C D r w + ratio Y Z r w ≤ Z/(r*w) + 2*(Y/w) + H/w := by
  have hx := add_pos hY hZ
  have hp : 0 < 1+r := by positivity
  have he : Z/(r*w)+Y/w+(Y+2*Z-2*C)/w -
      (trace Y Z C D r w + ratio Y Z r w) =
      ((1+r)*C-r*(Y+Z))^2/((Y+Z)*r*w*(1+r)) + D^2/((Y+Z)*w) := by
    rw [trace_eq hY hZ hr hw]
    unfold ratio
    field_simp
    ring
  have hn := sub_nonneg.mp (le_trans (b := ((1+r)*C-r*(Y+Z))^2/((Y+Z)*r*w*(1+r)) + D^2/((Y+Z)*w)) (by positivity) he.ge)
  refine hn.trans ?_
  rw [show 2*(Y/w) = Y/w+Y/w by ring]
  linarith [div_le_div_of_nonneg_right (show Y+2*Z-2*C ≤ Y+H by linarith) hw.le,
    add_div Y H w]


def entropy (x : ℝ) := x-1-log x

def deficit (Y Z B H r w M : ℝ) :=
  2*entropy (ratio Y Z r w) + entropy (Y/w) + entropy (Z/(r*w))/2 + log (Y/B)/2 + M*H

theorem projected_loss (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hw : 0 < w)
    (C D H M : ℝ) (hc : Z-H/2 ≤ C) (hH : 0 ≤ H) (hM : 1/(2*w) ≤ M)
    (hB : 0 < residual Y Z C D) :
    trace Y Z C D r w - 2 -
      log ((diagonal (Y+Z) C D/reference r w * (diagonal (Y+Z) C (-D)/reference r w) -
        (mixed Y Z C D / reference r w)^2) / (1-rho r ^ 2)) ≤
      2 * deficit Y Z (residual Y Z C D) H r w M := by
  have hv : 0 < ratio Y Z r w := by unfold ratio; positivity
  have hm : H/w ≤ 2*M*H := by
    have hh := mul_le_mul_of_nonneg_right hM hH
    rw [show 1/(2*w)*H = H/w/2 by field_simp] at hh
    linarith
  rw [det_ratio hY hZ hr hw]
  unfold deficit entropy
  rw [log_div (by positivity) hv.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div hY.ne' hB.ne',
    log_div hB.ne' hw.ne', log_div hY.ne' hw.ne']
  linarith only [trace_bound hY hZ hr hw C D H hc, hm, Real.log_le_sub_one_of_pos hv]

theorem diagonal_pos (hY : 0 < Y) (hZ : 0 < Z) {C D : ℝ}
    (hB : 0 < residual Y Z C D) : 0 < diagonal (Y+Z) C D := by
  have hx := add_pos hY hZ
  have h : (C+D)^2/(Y+Z) ≤ C^2/Z+D^2/Y := by
    field_simp
    nlinarith only [sq_nonneg (Y*C-Z*D)]
  unfold diagonal
  unfold residual at hB
  linarith


/-- The subcase with small deficit automatically satisfies both
angular thresholds for the mixed incidence inequality. The order of
the two projected vectors is chosen so that C*D ≥ 0. -/
theorem incidence_condition (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (C D H M : ℝ) (hc : Z-H/2 ≤ C) (hcd : 0 ≤ C*D) (hH : 0 ≤ H)
    (hM : 1/(2*w) ≤ M) (hB : 0 < residual Y Z C D)
    (hcost : deficit Y Z (residual Y Z C D) H r w M < 0.021) :
    let T₁ := diagonal (Y+Z) C D
    let T₂ := diagonal (Y+Z) C (-D)
    let q := |mixed Y Z C D| / √(T₁*T₂)
    1/2 < T₁ ∧ T₁ ≤ T₂ ∧ q < min (1 - 1/(2*T₁)) (1 - 1/(2*T₂)) := by
  dsimp only
  have hw' : 0 < w := by linarith
  have hrp : 0 < r := by linarith
  obtain ⟨hT,hs,hs'⟩ := reference_bounds hw hr hr'
  have ht : 0 < reference r w := by linarith
  have hx := add_pos hY hZ
  have hp := diagonal_pos hY hZ hB
  have hv : diagonal (Y+Z) C D ≤ diagonal (Y+Z) C (-D) := by
    unfold diagonal
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by nlinarith) hx.le) _
  have det : (mixed Y Z C D / reference r w)^2 <
      diagonal (Y+Z) C D/reference r w * (diagonal (Y+Z) C (-D)/reference r w) := by
    apply sub_pos.mp
    rw [div_mul_div_comm, ← sq, div_pow, ← sub_div, det_eq hY hZ]
    positivity
  have cost := (projected_loss hY hZ hrp hw' C D H M hc hH hM hB).trans_lt
    (show 2 * deficit Y Z (residual Y Z C D) H r w M < 0.042 by linarith)
  have he := angular hs hs' hT (div_pos hp ht) (div_le_div_of_nonneg_right hv ht.le) det cost
  rw [mul_div_cancel₀ _ ht.ne', abs_div, abs_of_pos ht, div_mul_div_comm, ← sq,
    sqrt_div (mul_pos hp (hp.trans_le hv)).le, Real.sqrt_sq ht.le,
    div_div_div_cancel_right₀ ht.ne'] at he
  let q := |mixed Y Z C D| / √(diagonal (Y+Z) C D * diagonal (Y+Z) C (-D))
  have hq : 0 ≤ q := by unfold q; positivity
  change 1/2 < diagonal (Y+Z) C D * (1-q) at he
  have h1 : 1/2 < diagonal (Y+Z) C D := by nlinarith [mul_nonneg hp.le hq]
  have h2 : q < 1 - 1/(2*diagonal (Y+Z) C D) := by
    rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1,hv,lt_min h2 (h2.trans_le (sub_le_sub_left ?_ _))⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

#print axioms incidence_condition
#print axioms projected_loss
#print axioms det_ratio
#print axioms trace_bound
end Quantitative.Angle
