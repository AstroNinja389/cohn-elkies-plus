import StrongGaussianMoments

/-! All ordered pairs of groups, including the discarded tails.
The partition is allowed to vary with the center of the Gaussian.
Only the Gaussian majorants are integrated. -/
noncomputable section
open Real MeasureTheory Finset
namespace Quantitative.FourPoint

def envelope (x : ℝ) := x + x^2

theorem interpolate_or_trivial {x y R z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (h : z ≤ R*(x*y) ∨ z^8 ≤ R^8*(x^5*y^5)) :
    z ≤ R * ((envelope x + envelope y) / 2) := by
  rcases h with h | h
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ hr)
    unfold envelope
    nlinarith [sq_nonneg (x-y)]
  · refine (interpolate hx hy hr h).trans (mul_le_mul_of_nonneg_left ?_ hr)
    unfold envelope majorant
    nlinarith

variable {ι J V : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def part (X : ι → V) (z : ℂ) (t : ℝ) (s : V) (I L : Finset ι) :=
  ∑ i ∈ I, ∑ l ∈ L, pair z t (X i) (X l) s

omit [Fintype ι] in
theorem part_eq (X : ι → V) (z : ℂ) (t : ℝ) (s : V) (I L : Finset ι) :
    part X z t s I L =
      localSum (fun i : I => X i - s) (fun l : L => X l - s)
        (fun i => weight z.re (X i) s) (fun l => weight z.re (X l) s)
        (fun i => angle z t (X i) s) (fun l => angle z t (X l) s) t := by
  unfold part localSum
  rw [← sum_coe_sort I (fun i => ∑ l ∈ L, pair z t (X i) (X l) s)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort L (fun l => pair z t (X i) (X l) s)]
  exact sum_congr rfl fun l _ => pair_formula z t _ _ _

omit [Fintype ι] in
theorem part_basic (X : ι → V) (z : ℂ) (t : ℝ) (s : V) (I L : Finset ι) :
    ‖part X z t s I L‖ ≤
      mass (fun i : I => weight z.re (X i) s) * mass (fun l : L => weight z.re (X l) s) := by
  rw [part_eq]
  unfold mass localSum
  rw [sum_mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_))
  simp only [norm_mul, GaussianAmplification.norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, weight, abs_of_pos (exp_pos _), le_refl]

omit [InnerProductSpace ℝ V] in
theorem partition_sum (X : ι → V) (z : ℂ) (t : ℝ) (s : V) (j : ι → J) :
    localized X z t s = ∑ c, ∑ e, part X z t s (block j c) (block j e) := by
  unfold localized part block
  rw [← sum_fiberwise univ j (fun i => ∑ l, pair z t (X i) (X l) s)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun i _ => (sum_fiberwise univ j (fun l => pair z t (X i) (X l) s)).symm

variable [FiniteDimensional ℝ V]

omit [Fintype ι] in
/-- For each group use either the trivial bound or its four-point count.
The two inputs to the latter estimate can have unrelated cardinalities. -/
theorem part_bound (X : ι → V) (z : ℂ) {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (s : V) (I L : Finset ι) {x y D E R : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (hI : mass (fun i : I => weight z.re (X i) s) ≤ D*x)
    (hL : mass (fun l : L => weight z.re (X l) s) ≤ E*y)
    (caseBound : D * E ≤ R ∨ ∃ B C : ℝ,
      Nonempty (GroupBound (fun i : I => X i - s) (fun i => weight z.re (X i) s) u t B) ∧
      Nonempty (GroupBound (fun l : L => X l - s) (fun l => weight z.re (X l) s) u t C) ∧
      (GaussianCS.width u t / t) ^ Module.finrank ℝ V * (D^5 * B) * (E^5 * C) ≤ R^8) :
    ‖part X z t s I L‖ ≤ R * ((envelope x + envelope y)/2) := by
  have hn (A : Finset ι) : 0 ≤ mass (fun i : A => weight z.re (X i) s) :=
    sum_nonneg fun _ _ => (exp_pos _).le
  apply interpolate_or_trivial hx hy hr
  rcases caseBound with h | ⟨B,C,⟨p⟩,⟨q⟩,h⟩
  · left
    refine (part_basic X z t s I L).trans ((mul_le_mul hI hL (hn L)
      ((hn I).trans hI)).trans ?_)
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · right
    rw [part_eq]
    have hb := p.bound_nn
    have hc := q.bound_nn
    have hQ : 0 < GaussianCS.width u t := by unfold GaussianCS.width; positivity
    have hd := (hn I).trans hI
    have he := (hn L).trans hL
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn I) hI 5) hb
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn L) hL 5) hc
    refine (local_bound hu ht p q _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ (GaussianCS.width u t / t) ^ Module.finrank ℝ V)) h2
      (mul_nonneg (pow_nonneg (hn L) 5) hc) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ x^5*y^5))
    ring

#print axioms part_bound
#print axioms partition_sum
end Quantitative.FourPoint
