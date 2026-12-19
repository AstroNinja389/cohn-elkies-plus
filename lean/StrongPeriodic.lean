import StrongBoxes
import StrongThetaEstimate

/-! Any uniform upper bound for the modulus of a finite theta sum
per center passes to cubic periodic packings, with no change of constant. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Quantitative.Cell
open Boxes FourPoint

variable (p : Cell)

abbrev Copies (m : ℕ) := ↥p.sites × ↥(box p.dim m)
def sample (m : ℕ) (i : p.Copies m) : Space p.dim := i.1.val + shift p.side i.2.val

theorem shift_sub (l : ℝ) {d : ℕ} (a b : Index d) :
    shift l (a-b) = shift l a - shift l b := by
  ext i
  simp [shift, mul_sub]

theorem sample_sep (m : ℕ) (i j : p.Copies m) (h : i ≠ j) :
    2 * radius p.dim ≤ dist (p.sample m i) (p.sample m j) := by
  have hn : i.1.val ≠ j.1.val ∨ i.2.val - j.2.val ≠ 0 := by
    by_contra! hh
    exact h (Prod.ext (Subtype.ext hh.1) (Subtype.ext (sub_eq_zero.mp hh.2)))
  rw [dist_eq_norm, sample, sample, add_sub_add_comm, ← shift_sub]
  exact p.sep _ i.1.property _ j.1.property _ hn

def displacement (z : ℂ) (x y : Space p.dim) (k : Index p.dim) :=
  Complex.exp (-π * z * (‖x - y - shift p.side k‖ : ℂ)^2)

theorem sample_kernel (m : ℕ) (z : ℂ) (i j : p.Copies m) :
    kernel z (p.sample m i) (p.sample m j) =
      p.displacement z i.1.val j.1.val (j.2.val - i.2.val) := by
  rw [kernel, displacement, sample, sample, add_sub_add_comm, shift_sub,
    ← neg_sub (shift p.side i.2.val) (shift p.side j.2.val), sub_neg_eq_add]

theorem sample_formula (m : ℕ) (z : ℂ) :
    finiteTheta (p.sample m) z / ((Fintype.card (p.Copies m) : ℕ) : ℂ) =
    (∑ x ∈ p.sites, ∑ y ∈ p.sites, ∑' k, (fraction m k : ℂ) * p.displacement z x y k)
       / (p.sites.card : ℂ) := by
  simp only [finiteTheta, Copies, Fintype.card_prod, Fintype.card_coe,
    Nat.cast_mul, Fintype.sum_prod_type, sample_kernel, average_eq]
  rw [mul_comm (p.sites.card : ℂ), ← div_div]
  congr 1
  simp only [← sum_div]
  congr 1
  rw [← sum_coe_sort p.sites]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, ← sum_coe_sort p.sites]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_coe_sort (box p.dim m)]
  exact sum_congr rfl fun n _ => sum_coe_sort (box p.dim m)
    (fun l => p.displacement z x y (l-n.val))

theorem sample_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun m => finiteTheta (p.sample m) z /
      (Fintype.card (p.Copies m) : ℂ)) atTop (𝓝 (p.gaussianSum z)) := by
  simp_rw [p.sample_formula]
  unfold gaussianSum
  refine Tendsto.div_const (tendsto_finsetSum _ (fun x _ =>
    tendsto_finsetSum _ fun y _ => ?_)) _
  exact average_limit (p.physical_kernel hz x y).summable


theorem copies_pos (hne : p.sites.Nonempty) (m : ℕ) :
    0 < (Fintype.card (p.Copies m) : ℝ) := by
  unfold Copies
  rw [ Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_box]
  have := Finset.card_pos.mpr hne
  positivity

theorem real_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => (finiteTheta (p.sample m) a).re /
      (Fintype.card (p.Copies m) : ℝ)) atTop (𝓝 (p.gaussianSum a).re) := by
  have hh := (Complex.continuous_re.tendsto _).comp (p.sample_limit (z := a) ha)
  simp only [Function.comp_def] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- The real theta inputs need only be proved once for the periodic
packing. The estimates on finite subsets may use different labels in
each box, with the comparison parameters p fixed. -/
theorem periodic_estimate {J : Type*} [Fintype J] [DecidableEq J]
    {u t R S : ℝ} {z : ℂ} (hz : 0 < z.re) (hu : 0 < u) (ht : 0 < t)
    (hr : 0 ≤ R) (hne : p.sites.Nonempty)
    (P : ∀ m, Subdivision (p.sample m) z u t R J)
    (hp : ∀ m c, (P m).p c = (P 0).p c)
    (hS : 1 ≤ S)
    (hθ : ∀ c, ((P 0).p c) ^ (Module.finrank ℝ (Space p.dim) / 2 : ℝ) *
      (p.gaussianSum ((P 0).p c)).re ≤ S) :
    ‖factor (Module.finrank ℝ (Space p.dim)) z‖ * ‖p.gaussianSum (z - Complex.I*t)‖ ≤
      2 * R * (Fintype.card J : ℝ)^2 * S := by
  have hz' : 0 < (z - Complex.I*t).re := by simpa using hz
  have lim := (p.sample_limit hz').norm.const_mul ‖factor (Module.finrank ℝ (Space p.dim)) z‖
  refine ge_of_tendsto (x := 𝓝[>] S)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
      (2 * R * (Fintype.card J : ℝ)^2)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : S < b := hb
  change _ ≤ 2 * R * (Fintype.card J : ℝ)^2 * b
  have hall : ∀ᶠ m : ℕ in atTop, ∀ c,
      ((P m).p c) ^ (Module.finrank ℝ (Space p.dim) / 2 : ℝ) *
      (finiteTheta (p.sample m) ((P m).p c)).re ≤ b * Fintype.card (p.Copies m) := by
    refine eventually_all.mpr fun c => ?_
    have hlim := (p.real_limit ((P 0).pos c)).const_mul
      (((P 0).p c) ^ (Module.finrank ℝ (Space p.dim) / 2 : ℝ))
    filter_upwards [hlim.eventually_le_const ((hθ c).trans_lt hb')] with m hm
    rw [hp m c]
    rw [← mul_div_assoc] at hm
    exact (div_le_iff₀ (p.copies_pos hne m)).mp hm
  refine le_of_tendsto lim ?_
  filter_upwards [hall] with m hm
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc, div_le_iff₀ (p.copies_pos hne m),
    mul_assoc (2 * R * _)]
  exact finite_estimate (P m) hz hu ht hr
    (le_mul_of_one_le_left (p.copies_pos hne m).le (hS.trans hb'.le)) hm

#print axioms periodic_estimate
#print axioms sample_sep
#print axioms sample_limit
end Quantitative.Cell
