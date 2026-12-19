import StrongStationary

/-! A purely geometric counting condition implies the theta estimate.
The two energies may have slightly different radii inside one band.
Using their mean in Z gives the exact identity at finite dimension. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

variable {ι V : Type} [NormedAddCommGroup V]

def Zval (d : ℕ) (X : ι → V) (b : Diff ι × Diff ι) : ℝ :=
  π^2 * (‖difference X b.1‖^2 + ‖difference X b.2‖^2) / (8*d)

def Hval (d : ℕ) (X : ι → V) (b : Diff ι × Diff ι) : ℝ :=
  π^2 * ‖difference X b.1 - difference X b.2‖^2 / (4*d)

theorem cost_identity {d : ℕ} (hd : 0 < d) (u Q : ℝ) (X : ι → V) (b : Diff ι × Diff ι) :
    cost u Q (difference X) b =
      exp (d * (8*u/π * Zval d X b - 4*Q/π * Hval d X b)) := by
  unfold cost Zval Hval
  congr 1
  field_simp

def geomRate (d : ℕ) (a r Q y : ℝ) (X : ι → V) (b : Diff ι × Diff ι) :=
  model (widthAt a r) r (π*y/(4*a) - Zval d X b) (Zval d X b) + 4*Q/π * Hval d X b

theorem cost_rate {a r y δ : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < y)
    {d : ℕ} (hd : 0 < d) (Q : ℝ) (X : ι → V) (b : Diff ι × Diff ι) :
    exp (d * (geomRate d a r Q y X b + δ)) * cost (alphaAt a r) Q (difference X) b =
      exp (d * (valueAt a r + δ + penalty a y)) := by
  rw [cost_identity hd, ← exp_add, ← mul_add]
  have h := cancellation ha hr hy (Z := Zval d X b) (sub_add_cancel (π*y/(4*a)) _)
  unfold geomRate
  congr 2
  linarith only [h]

/-- Number of quadruples, including multiplicity. For l length bands
and k Gram labels the extra loss on the logarithmic scale is
(2 log l + log k)/d. The labels can be chosen freely for each set. -/
def Quadruples (M : Mesh) (V : Type) [NormedAddCommGroup V]
    (d : ℕ) (a r Q δ : ℝ) : Prop :=
  ∀ c : M.Label, c.2.val < M.N → ∀ {ι : Type} [Fintype ι] (X : ι → V),
    (∀ i j, i ≠ j → 2 * radius d ≤ dist (X i) (X j)) →
    (∀ i, |scaledSq d a (X i) 0 - M.node c| ≤ 1 / (M.N : ℝ)) →
    ∃ (l k : ℕ) (j : Diff ι → Fin l) (g : Diff ι × Diff ι → Fin k),
      0 < l ∧ 0 < k ∧ ∀ i e, ∀ b ∈ gramClass j g i e,
        ((l : ℝ)^2 * k) * (gramClass j g i e).card ≤
          Fintype.card ι * exp (d * (geomRate d a r Q (M.node c) X b + δ))

variable {M : Mesh} {d : ℕ} {a r t δ : ℝ}

theorem count_to_geometry [InnerProductSpace ℝ V]
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d)
    (hc : Quadruples M V d a r (GaussianCS.width (alphaAt a r) t) δ) :
    Geometry M V d (alphaAt a r) t a (valueAt a r + δ + 5/(2*M.N)) := by
  intro c h ι _ X hs hx
  obtain ⟨l,k,j,g,hl,hk,hb⟩ := hc c h X hs hx
  let W := exp (d * (valueAt a r + δ + penalty a (M.node c)))
  have hp : 0 < (l : ℝ)^2 * k := by positivity
  refine ⟨l,k,j,g,W / ((l : ℝ)^2*k), by unfold W; positivity, ?_, ?_⟩
  · intro i e b hmem
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm _ ((l : ℝ)^2*k), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hb i e b hmem) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc]
    exact congrArg (fun w : ℝ => (Fintype.card ι : ℝ) * w)
      (cost_rate (δ := δ) ha hr (M.node_pos c) hd (GaussianCS.width (alphaAt a r) t) X b)
  · rw [mul_div_cancel₀ _ hp.ne']
    unfold W
    exact le_of_eq (by congr 2; ring)

#print axioms cost_rate
#print axioms count_to_geometry
end Quantitative.FourPoint
