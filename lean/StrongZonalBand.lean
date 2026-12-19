import StrongZonalShift
import StrongZonalDiagonal

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def band (k m : ℕ) (r : ℝ) (x y : Vec n) :=
  blend m r (fun j => Q (k+j+1) x y)

def total (m : ℕ) (r : ℝ) := blend m r (fun _ => 1)

theorem band_diag (hn : 4 ≤ n) {x : Vec n} (hx : len x = 1) (k m : ℕ) {r : ℝ}
    (hr : 0 < r) : 0 ≤ band k m r x x ∧ band k m r x x ≤ total m r*weight n (k+1) := by
  unfold band
  simp_rw [Q_diag hn hx]
  constructor
  · exact sum_nonneg fun j hj => mul_nonneg (coeff_nn hr hj) (weight_pos hn _).le
  rw [mul_comm, total,← blend_scale]
  apply blend_mono hr
  intro j
  rw [mul_one]
  exact weight_mono hn (by omega)

variable {I : Type} [Fintype I] (v : I → Vec n)

theorem band_sum (k m : ℕ) (r : ℝ) (f : Vec n → Vec n → ℝ) :
    (∑ i, ∑ j, band k m r (v i) (v j)*f (v i) (v j)) =
      blend m r (fun l => ∑ i, ∑ j, Q (k+l+1) (v i) (v j)*f (v i) (v j)) := by
  simp only [band,blend,sum_mul,mul_sum, mul_assoc]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]

def score (k m : ℕ) (r : ℝ) (l : ℕ) :=
  ∑ i, ∑ j, Q l (v i) (v j)*band k m r (v i) (v j)

theorem score_eq (k m : ℕ) (r : ℝ) (l : ℕ) :
    score v k m r l = blend m r (fun j => moment v (k+j+1) l) := by
  unfold score
  simp_rw [mul_comm (Q l _ _) (band _ _ _ _ _)]
  exact band_sum v k m r (Q l)

theorem score_nn (hn : 4 ≤ n) (k m : ℕ) {r : ℝ} (hr : 0 < r) (l : ℕ) :
    0 ≤ score v k m r l := by
  rw [score_eq]
  exact sum_nonneg fun i hi => mul_nonneg (coeff_nn hr hi) (moment_nn hn v _ _)

def square (k m : ℕ) (r : ℝ) := ∑ i, ∑ j, (band k m r (v i) (v j))^2

theorem square_eq (k m : ℕ) (r : ℝ) :
    square v k m r = blend m r (fun j => score v k m r (k+j+1)) := by
  simp only [square,pow_two]
  exact band_sum v k m r (band k m r)

theorem square_lower (hn : 4 ≤ n) (hv : ∀ i, len (v i) = 1) (k m : ℕ) {r : ℝ}
    (hr : 0 < r) : baseMass n (k+1)*(Fintype.card I:ℝ)^2 ≤ square v k m r := by
  rw [square_eq]
  refine le_trans ?_ (blend_lower hr m (fun j => score_nn v hn k m hr (k+j+1)))
  rw [Nat.add_zero,score_eq]
  exact (moment_diag hn hv (k+1)).trans
    (blend_lower hr m (F := fun j => moment v (k+j+1) (k+1)) (fun _ => moment_nn hn v _ _))

end Quantitative.Zonal
#print axioms Quantitative.Zonal.square_lower
#print axioms Quantitative.Zonal.band_diag
