import StrongTests

/-! Spatial dilation preserves the packing condition. The corresponding
Fourier dilation preserves the radial function times the radius to power d. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative

theorem shift_mul (t l : ℝ) {d : ℕ} (n : Fin d → ℤ) :
    shift (t * l) n = t • shift l n := by
  ext i
  simp [shift, mul_assoc]

namespace Cell
variable (p : Cell) {t : ℝ}

def dilate (ht : 1 ≤ t) : Cell where
  dim := p.dim
  positive := p.positive
  side := t * p.side
  side_pos := mul_pos (zero_lt_one.trans_le ht) p.side_pos
  sites := p.sites.image (fun x => t • x)
  sep := by
    intro x hx y hy n hn
    obtain ⟨x, hxx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hyy, rfl⟩ := Finset.mem_image.mp hy
    have hu := p.sep x hxx y hyy n (hn.imp_left (fun h e => h (congrArg (t • ·) e)))
    rw [shift_mul, ← smul_sub, ← smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le ht)]
    exact hu.trans (le_mul_of_one_le_left (norm_nonneg _) ht)

private def mean (d : ℕ) (S : Finset (Space d)) (l : ℝ) (z : ℂ) : ℂ :=
  (∑ x ∈ S, ∑ y ∈ S, ∑' n : Fin d → ℤ,
    Complex.exp (-π * z * (‖x - y - shift l n‖ : ℂ) ^ 2)) / S.card

private theorem pair_scale {d : ℕ} (x y : Space d) (l : ℝ) (n : Fin d → ℤ)
    (ht' : 0 < t) :
    ‖t • x - t • y - shift (t*l) n‖ = t * ‖x - y - shift l n‖ := by
  rw [shift_mul, ← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht']

private theorem exp_scale (z : ℂ) (t r : ℝ) :
    Complex.exp (-π * z * ((t * r : ℝ) : ℂ) ^ 2) =
    Complex.exp (-π * ((t : ℂ)^2 * z) * (r : ℂ)^2) := by
  rw [Complex.ofReal_mul]
  congr 1
  ring

private theorem mean_scale {d : ℕ} (S : Finset (Space d)) (l : ℝ) (z : ℂ)
    (ht' : 0 < t) :
    mean d (S.image (fun x => t • x)) (t*l) z = mean d S l ((t : ℂ)^2 * z) := by
  have hi := smul_right_injective (Space d) ht'.ne'
  unfold mean
  rw [Finset.card_image_of_injective _ hi, Finset.sum_image hi.injOn]
  apply congrArg (· / (S.card : ℂ))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  apply tsum_congr
  intro n
  rw [pair_scale x y l n ht']
  exact exp_scale z t _

theorem gaussian_dilate (ht : 1 ≤ t) (z : ℂ) :
    (p.dilate ht).gaussianSum z = p.gaussianSum ((t : ℂ) ^ 2 * z) :=
  mean_scale p.sites p.side z (zero_lt_one.trans_le ht)

theorem physical_dilate (ht : 1 ≤ t) (w : Weight) :
    physical w (p.dilate ht) = p.scaledPhysical w t := by
  unfold physical scaledPhysical
  simp_rw [p.gaussian_dilate ht]
  rfl

end Cell

theorem radial_scale (w : Weight) (d : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    t ^ d * radial w d t (r ^ 2) = radial w d 1 ((r / t) ^ 2) := by
  unfold radial
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  unfold radialIntegrand
  simp only [Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_pow, Complex.ofReal_div]
  rw [mul_comm ((t : ℂ) ^ 2) (curve s), ← mul_assoc, mul_left_comm ((t : ℂ) ^ d),
    ← mul_pow, scale_root ht]
  congr 2
  rw [mul_inv_rev, div_pow]
  ring

theorem normalized_scale (w : Weight) (d : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    r ^ d * radial w d t (r ^ 2) =
      (r / t) ^ d * radial w d 1 ((r / t) ^ 2) := by
  rw [← radial_scale w d ht, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ht.ne']

#print axioms Cell.physical_dilate
#print axioms normalized_scale
end Quantitative
