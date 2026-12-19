import StrongScaling

/-! A single positive interval and bounds for the two negative tails
suffice for the countable Fourier comparisons. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Quantitative

def profile (w : Weight) (d : ℕ) (r : ℝ) := r ^ d * radial w d 1 (r ^ 2)
def budget (d : ℕ) := exp (-2e-10 * (d / 2 : ℝ))

structure Windows (w v : Weight) (d : ℕ) where
  l : ℝ
  b : ℝ
  q : ℝ
  m : ℝ
  M : ℝ
  hl : 1 ≤ l
  hb : l ≤ b
  hq : 1 < q
  hm : 0 < m
  hM : m ≤ M
  main_sign : ∀ r, 0 < r → r < l → 0 ≤ radial w d 1 (r ^ 2)
  test_sign : ∀ r, 0 ≤ r → r < b * q → 0 ≤ radial v d 1 (r ^ 2)
  first : ∀ r, l ≤ r → r < b * q → m ≤ profile v d r
  peak : ∀ r, b ≤ r → r < b * q → M ≤ profile v d r
  main_tail : ∀ (n : ℕ) r, l * q ^ n ≤ r →
    -profile w d r ≤ budget d / 2 * (1 / 2) ^ n * m
  test_tail : ∀ (n : ℕ) r, b * q * q ^ n ≤ r →
    -profile v d r ≤ 1 / 4 * (1 / 2) ^ n * M

namespace Windows
variable {w v : Weight} {d : ℕ} (a : Windows w v d)

def row (i j : ℕ) : ℝ :=
  if i < j then 1 / 4 * (1 / 2) ^ (j - (i + 1)) else 0
def charge (d j : ℕ) : ℝ := budget d / 2 * (1 / 2) ^ j

theorem rowSum (i : ℕ) : HasSum (row i) (1 / 2) := by
  have h : HasSum (fun n => row i (n + (i + 1))) (1 / 2) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left (1 / 4)
    convert hg using 1
    · ext n
      simp only [row, ite_eq_left (show i < n + (i + 1) by omega), Nat.add_sub_cancel]
    · norm_num
  have hh := (hasSum_nat_add_iff (f := row i) (i+1)).mp h
  have hz : ∑ j ∈ Finset.range (i+1), row i j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    exact ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rwa [hz, add_zero] at hh

theorem chargeSum (d : ℕ) : HasSum (charge d) (budget d) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_left (budget d / 2)
  convert h using 1
  · rfl
  · ring

def lower (i : ℕ) := if i = 0 then a.l else a.b
def floorAt (i : ℕ) := if i = 0 then a.m else a.M
def top (i : ℕ) := a.b * a.q * a.q ^ i
def inside (i : ℕ) (r : ℝ) := a.lower i * a.q ^ i ≤ r ∧ r < a.top i

open Classical in
def credit (i : ℕ) (x : ℝ) :=
  if a.inside i (√x) then a.floorAt i / (√x) ^ d else 0

theorem qpos : 0 < a.q := zero_lt_one.trans a.hq
theorem bpos : 0 < a.b := zero_lt_one.trans_le (a.hl.trans a.hb)
theorem large (i : ℕ) : 1 ≤ a.q ^ i := one_le_pow₀ a.hq.le

theorem start (i : ℕ) : a.l ≤ a.lower i := by
  unfold lower
  split
  · exact le_rfl
  · exact a.hb

theorem amounts (i : ℕ) : a.m ≤ a.floorAt i ∧ a.floorAt i ≤ a.M := by
  unfold floorAt
  split <;> simp [a.hM]

theorem cover {r : ℝ} (hr : a.l ≤ r) : ∃ j, a.inside j r := by
  have he : ∃ j, r < a.top j := by
    have hp := mul_pos a.bpos a.qpos
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (r / (a.b * a.q)) a.hq
    exact ⟨j, by rw [top, mul_comm]; exact (div_lt_iff₀ hp).mp hj⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa [lower] using hr
  | succ n =>
    have hn := le_of_not_gt (Nat.find_min he (m := n) (by omega))
    simpa [lower, top, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hn

theorem range_credit (i : ℕ) (x : ℝ) :
    0 ≤ a.credit i x ∧ a.credit i x ≤ a.M / (a.q ^ i) ^ d := by
  have hp := a.hm.trans_le a.hM
  have hi := a.hm.trans_le (a.amounts i).1
  have hq := a.qpos
  unfold credit
  split
  · next h =>
      have h' := (le_mul_of_one_le_left (pow_pos hq i).le
        (a.hl.trans (a.start i))).trans h.1
      exact ⟨by positivity, div_le_div₀ hp.le (a.amounts i).2 (by positivity)
        (pow_le_pow_left₀ (pow_pos hq i).le h' d)⟩
  · exact ⟨le_rfl, by positivity⟩

theorem contribution {c : ℕ → ℝ} (hc : Summable c) (hp : ∀ i, 0 ≤ c i)
    (x : ℝ) (i : ℕ) :
    c i * a.credit i x ≤ ∑' j, c j * a.credit j x := by
  have hn (j : ℕ) := mul_nonneg (hp j) (a.range_credit j x).1
  have hs : Summable (fun j => c j * a.credit j x) := by
    refine Summable.of_nonneg_of_le hn (fun j => mul_le_mul_of_nonneg_left
      ((a.range_credit j x).2.trans ?_) (hp j)) (hc.mul_right a.M)
    exact div_le_self (a.hm.trans_le a.hM).le (one_le_pow₀ (a.large j))
  exact hs.le_tsum i fun j _ => hn j

theorem loss (x : ℝ) (hx : 0 < x) :
    -radial w d 1 x ≤ ∑' i, charge d i * a.credit i x := by
  have hn (i : ℕ) : 0 ≤ charge d i := by unfold charge budget; positivity
  let r := √x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have e : r ^ 2 = x := Real.sq_sqrt hx.le
  by_cases h : r < a.l
  · have hs := a.main_sign r hr h
    rw [e] at hs
    exact (neg_nonpos.mpr hs).trans (tsum_nonneg fun i =>
      mul_nonneg (hn i) (a.range_credit i x).1)
  obtain ⟨j,hj⟩ := a.cover (le_of_not_gt h)
  refine le_trans ?_ (a.contribution (chargeSum d).summable hn x j)
  rw [credit, ite_eq_left hj, ← mul_div_assoc, le_div_iff₀ (pow_pos hr d)]
  have he := a.main_tail j r ((mul_le_mul_of_nonneg_right (a.start j)
    (pow_pos a.qpos j).le).trans hj.1)
  unfold profile at he
  rw [e, mul_comm (r ^ d), ← neg_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (a.amounts j).1 (hn j))

theorem row_nonneg (i j : ℕ) : 0 ≤ row i j := by
  unfold row
  split <;> norm_num

theorem tail_band {r : ℝ} {i : ℕ} (h : a.top i ≤ r) :
    ∃ j, a.inside j r ∧ i < j ∧
      a.b * a.q * a.q ^ (j - (i+1)) ≤ r / a.q ^ i := by
  have hp := mul_pos a.bpos a.qpos
  have hb : a.b ≤ a.b * a.q := le_mul_of_one_le_right a.bpos.le a.hq.le
  obtain ⟨j,hj⟩ := a.cover (a.hb.trans (hb.trans
    ((le_mul_of_one_le_right hp.le (a.large i)).trans h)))
  have hij : i < j := by
    by_contra! hji
    have hu : a.top j ≤ a.top i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.hq.le hji) hp.le
    exact hj.2.not_ge (hu.trans h)
  refine ⟨j, hj, hij, ?_⟩
  rw [le_div_iff₀ (pow_pos a.qpos i), mul_assoc, ← pow_add, mul_assoc,
    ← pow_succ', show j - (i+1) + i + 1 = j by omega]
  have hh := hj.1
  rwa [lower, ite_eq_right (by omega : j ≠ 0)] at hh

theorem positive_band (i : ℕ) {r : ℝ} (hi : a.inside i r) :
    a.floorAt i ≤ profile v d (r / a.q ^ i) := by
  have hl := (le_div_iff₀ (pow_pos a.qpos i)).mpr hi.1
  have hr := (div_lt_iff₀ (pow_pos a.qpos i)).mpr hi.2
  unfold lower at hl
  unfold floorAt
  by_cases h : i = 0
  · rw [ite_eq_left h] at hl ⊢
    exact a.first _ hl hr
  · rw [ite_eq_right h] at hl ⊢
    exact a.peak _ hl hr

theorem test (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    a.credit i x ≤ radial v d (a.q ^ i) x + ∑' j, row i j * a.credit j x := by
  let r := √x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e : r ^ 2 = x := Real.sq_sqrt hx
  have hp := pow_pos a.qpos i
  have hs : r ^ d * radial v d (a.q ^ i) x = profile v d (r / a.q ^ i) := by
    simpa only [e, profile] using normalized_scale v d hp r
  have hn : 0 ≤ ∑' j, row i j * a.credit j x := tsum_nonneg (fun j => mul_nonneg (row_nonneg i j) (a.range_credit j x).1)
  by_cases h : r < a.top i
  · refine le_add_of_le_of_nonneg ?_ hn
    by_cases h' : a.inside i r
    · have hpos := lt_of_lt_of_le (mul_pos
        (zero_lt_one.trans_le (a.hl.trans (a.start i))) hp) h'.1
      rw [credit, ite_eq_left h', div_le_iff₀ (pow_pos hpos d), mul_comm, hs]
      exact a.positive_band i h'
    · rw [credit, ite_eq_right h']
      have ht := a.test_sign (r / a.q ^ i) (div_nonneg hr hp.le)
        ((div_lt_iff₀ hp).mpr h)
      have hd := radial_scale v d hp r
      rw [e] at hd
      exact nonneg_of_mul_nonneg_right (hd.symm ▸ ht : 0 ≤
        (a.q ^ i) ^ d * radial v d (a.q ^ i) x) (pow_pos hp d)
  have h' : ¬a.inside i r := fun hi => h hi.2
  rw [credit, ite_eq_right h', add_comm, ← neg_le_iff_add_nonneg]
  obtain ⟨j,hj,hij,hlo⟩ := a.tail_band (le_of_not_gt h)
  refine le_trans ?_ (a.contribution (rowSum i).summable (row_nonneg i) x j)
  have hpos := lt_of_lt_of_le (mul_pos
    (zero_lt_one.trans_le (a.hl.trans (a.start j))) (pow_pos a.qpos j)) hj.1
  rw [credit, ite_eq_left hj, ← mul_div_assoc, le_div_iff₀ (pow_pos hpos d),
    neg_mul, mul_comm, hs, row, ite_eq_left hij, floorAt, ite_eq_right (by omega : j ≠ 0)]
  exact a.test_tail _ _ hlo

theorem top_large (i : ℕ) : 1 ≤ a.top i :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (a.hl.trans a.hb) a.hq.le) (a.large i)

def tests (hw : GaussianWeight w d) (hv : GaussianWeight v d)
    : RadialTests w v d where
  scale := fun i => a.q ^ i
  large := a.large
  main_gaussian := hw
  test_gaussian := hv
  A := a.credit
  K := a.M * (a.b * a.q) ^ d
  hK := mul_nonneg (a.hm.trans_le a.hM).le (pow_pos (mul_pos a.bpos a.qpos) d).le
  R := a.top
  hR := a.top_large
  positive := fun i x _ => (a.range_credit i x).1
  height := by
    intro i x _
    refine (a.range_credit i x).2.trans (le_of_eq ?_)
    have hb := a.bpos
    have hq := a.qpos
    unfold top
    rw [mul_pow (a.b * a.q)]
    field_simp
  support := by
    intro i x hx
    have he := Real.lt_sqrt_of_sq_lt hx
    exact ite_eq_right (fun h => h.2.not_ge he.le)
  T := row
  Tpos := row_nonneg
  Tsum := fun i => (rowSum i).summable
  small := fun i => (rowSum i).tsum_eq.le
  c := charge d
  cpos := by intro i; unfold charge budget; positivity
  csum := (chargeSum d).summable
  cost := (chargeSum d).tsum_eq.le
  test := a.test
  loss := a.loss

#print axioms rowSum
#print axioms cover
#print axioms test
#print axioms loss
#print axioms tests

end Windows

/-- Only the two undilated integrals require estimates on the packing. -/
def WindowEstimates : Prop :=
  ∃ (w v : Weight) (a b C : ℝ), 0 < a ∧ 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode w d) a b C ∧
      GaussianWeight w d ∧ GaussianWeight v d ∧ Nonempty (Windows w v d) ∧
      ∀ p : Cell, p.dim = d →
        physical w p ≤ exp (-4.31e-11 * (d / 2 : ℝ)) ∧
        physical v p ≤ exp (1e-11 * (d / 2 : ℝ))

private theorem scale_bound {v : Weight} {d : ℕ} {B : ℝ}
    (h : ∀ p : Cell, p.dim = d → physical v p ≤ B)
    (p : Cell) (hp : p.dim = d) {t : ℝ} (ht : 1 ≤ t) :
    p.scaledPhysical v t ≤ B :=
  (p.physical_dilate ht v).symm.le.trans (h (p.dilate ht) hp)

theorem window_to_tests (est : WindowEstimates) : TestEstimates := by
  obtain ⟨w, v, a, b, C, ha, hb, hC, tests⟩ := est
  refine ⟨w, v, a, b, C, ha, hb, hC, ?_⟩
  filter_upwards [tests] with d hd
  obtain ⟨ho, hw, hv, ⟨r⟩, h⟩ := hd
  refine ⟨ho, r.tests hw hv, fun p hp => ⟨(h p hp).1, fun i => ?_⟩⟩
  exact scale_bound (v := v) (d := d) (fun u hu => (h u hu).2)
    p hp ((r.tests hw hv).large i)

theorem window_certificate (est : WindowEstimates) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) :=
  radial_certificate (window_to_tests est)

#print axioms window_to_tests
#print axioms window_certificate
end Quantitative
