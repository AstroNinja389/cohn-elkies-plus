import StrongJacobi

/-! Average the shifted Jacobi identity over both representatives.
All frequencies, including zero, are included in the two sums. -/
noncomputable section
open Real Complex
open scoped ComplexConjugate
namespace Quantitative.Cell
open Jacobi

variable (p : Cell)

def offset (x y : Space p.dim) (i : Fin p.dim) := x i / p.side - y i / p.side

def character (k : Fin p.dim → ℤ) (x : Space p.dim) :=
  ∏ i, phase (x i / p.side) (k i)

def amplitude (k : Fin p.dim → ℤ) := ∑ x ∈ p.sites, p.character k x

def theta (a : ℂ) : ℂ :=
  (∑ x ∈ p.sites, ∑ y ∈ p.sites, kernel a (p.offset x y)) / p.sites.card

def dualTerm (a : ℂ) (k : Fin p.dim → ℤ) : ℂ :=
  (p.side : ℂ) ^ p.dim * (a ^ (1 / 2 : ℂ)) ^ p.dim *
  (∏ i, weight a (k i)) * ((‖p.amplitude k‖ ^ 2 : ℝ) : ℂ) / (p.sites.card : ℂ) ^ 2

def dualTheta (a : ℂ) := ∑' k, p.dualTerm a k

theorem pair_square (k : Fin p.dim → ℤ) :
    (∑ x ∈ p.sites, ∑ y ∈ p.sites, ∏ i, phase (p.offset x y i) (k i)) =
      ((‖p.amplitude k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold amplitude character
  rw [map_sum, Finset.sum_mul_sum]
  simp only [offset, phase_sub, Finset.prod_mul_distrib, map_prod]

theorem theta_poisson (a : ℂ) (ha : 0 < a.re) :
    p.theta a = (p.intensity : ℂ) * p.dualTheta a := by
  let f := fun (x y : Space p.dim) (k : Fin p.dim → ℤ) =>
    (a ^ (1 / 2 : ℂ)) ^ p.dim * ∏ i, (weight a (k i) * phase (p.offset x y i) (k i))
  have h (x y : Space p.dim) : HasSum (f x y) (kernel a (p.offset x y)) :=
    transform ha _
  have hx (x : Space p.dim) :
      HasSum (fun k => ∑ y ∈ p.sites, f x y k)
        (∑ y ∈ p.sites, kernel a (p.offset x y)) :=
    hasSum_sum (f := f x) (fun y _ => h x y)
  have ht : HasSum (fun k => ∑ x ∈ p.sites, ∑ y ∈ p.sites, f x y k)
      (∑ x ∈ p.sites, ∑ y ∈ p.sites, kernel a (p.offset x y)) :=
    hasSum_sum (f := fun x k => ∑ y ∈ p.sites, f x y k) (fun x _ => hx x)
  unfold dualTheta
  rw [← tsum_mul_left]
  symm
  apply HasSum.tsum_eq
  refine (ht.div_const (p.sites.card : ℂ)).congr_fun ?_
  intro k
  dsimp only [f]
  simp only [Finset.prod_mul_distrib, ← Finset.mul_sum, p.pair_square]
  unfold intensity dualTerm
  push_cast
  have hs : (p.side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.side_pos.ne'
  by_cases hn : (p.sites.card : ℂ) = 0
  · simp [hn]
  · field_simp

/-- Convert the parameter z in exp(-π z ‖v‖²) to Jacobi's reciprocal
parameter, in units of the period. -/
def reciprocal (z : ℂ) := (z * (p.side : ℂ) ^ 2)⁻¹

theorem reciprocal_pos {z : ℂ} (hz : 0 < z.re) : 0 < (p.reciprocal z).re := by
  have hr : 0 < (z * (p.side : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    exact mul_pos hz (pow_pos p.side_pos _)
  have hn : z * (p.side : ℂ) ^ 2 ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hr
    exact lt_irrefl _ hr
  rw [reciprocal, Complex.inv_re]
  exact div_pos hr (Complex.normSq_pos.mpr hn)

theorem physical_kernel {z : ℂ} (hz : 0 < z.re) (x y : Space p.dim) :
    HasSum (fun n : Fin p.dim → ℤ =>
      Complex.exp (-π * z * (‖x - y - shift p.side n‖ : ℂ) ^ 2))
      (kernel (p.reciprocal z) (p.offset x y)) := by
  have hs : (p.side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.side_pos.ne'
  unfold kernel
  refine (product_sum (fun i => shifted (p.reciprocal z) (p.offset x y i))
    (fun i => shifted_summable (p.reciprocal_pos hz) (p.offset x y i))).summable.hasSum.congr_fun ?_
  intro n
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold shifted
  congr 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, offset, shift,
    reciprocal, div_inv_eq_mul]
  push_cast
  field_simp
  ring

/-- The diagonal is included. This is the mean over the base centers
of the full sum over all translated centers. -/
def gaussianSum (z : ℂ) : ℂ :=
  (∑ x ∈ p.sites, ∑ y ∈ p.sites, ∑' n : Fin p.dim → ℤ,
    Complex.exp (-π * z * (‖x - y - shift p.side n‖ : ℂ) ^ 2)) / p.sites.card

theorem gaussian_poisson {z : ℂ} (hz : 0 < z.re) :
    p.gaussianSum z = (p.intensity : ℂ) * p.dualTheta (p.reciprocal z) := by
  rw [← p.theta_poisson _ (p.reciprocal_pos hz)]
  unfold gaussianSum theta
  simp_rw [fun x y => (p.physical_kernel hz x y).tsum_eq]

#print axioms gaussian_poisson
#print axioms physical_kernel
#print axioms pair_square
#print axioms theta_poisson
end Quantitative.Cell
