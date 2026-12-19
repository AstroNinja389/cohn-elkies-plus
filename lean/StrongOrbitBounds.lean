import StrongOrbitMean

noncomputable section
open Real Matrix MeasureTheory Quantitative.Code SpherePacking.Alternative
namespace Quantitative.Orbit

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J] {L s γ k : ℝ}

def overlap (P : S n → Matrix J J ℝ) (x y : S n) := trace ((P x)ᵀ * (P y))

theorem overlap_cont (P : S n → Matrix J J ℝ)
    (hp : ∀ i j, Regular onSphere (fun x => P x i j)) :
    Continuous (Function.uncurry (overlap P)) := by
  change Continuous (fun z : S n × S n => trace ((P z.1)ᵀ * P z.2))
  simp_rw [← pair_trace]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hp i j).cont.comp continuous_fst).mul ((hp i j).cont.comp continuous_snd)

theorem overlap_diag (P : S n → Matrix J J ℝ) (c : S n → ℝ)
    (h : ∀ x, Scaled (P x) (c x) k) (hc : ∀ x, c x ≤ 1) (hk : 0 ≤ k)
    (x : S n) : haar (overlap P) x x ≤ k := by
  let ν := (radialOrthogonalHaar n).inv
  let _ : IsProbabilityMeasure ν := ⟨by
    change (radialOrthogonalHaar n).inv Set.univ = 1
    simp [Measure.inv_apply]⟩
  have he (y : S n) : overlap P y y ≤ k := by
    rw [overlap,(h y).symm,(h y).sq,trace_smul,(h y).tr,smul_eq_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (h y).nn hk) (hc y)).trans
      (mul_le_of_le_one_left hk (hc y))
  by_cases hi : Integrable (fun g => overlap P (act g x) (act g x)) ν
  · simpa only [integral_const,probReal_univ,one_smul] using!
      integral_mono hi (integrable_const k) (fun g => he (act g x))
  exact (integral_undef hi).trans_le hk

theorem overlap_shift [DecidableEq J] (P : S n → Matrix J J ℝ)
    (T : Matrix I J ℝ) (B : S n → Matrix I J ℝ)
    (hp : ∀ i j, Regular onSphere (fun x => P x i j))
    (ht : Tᵀ*T = 1) (hb : ∀ x y, (B x)ᵀ*B y = dot x y • (1 : Matrix J J ℝ))
    (hs : ∀ x, (P x)ᵀ = P x) (he : ∀ x, Tᵀ*B x*P x = √L • P x)
    (hL : 0 ≤ L) (hg : s + γ ≤ L) :
    FiniteGram (fun x y => (dot x y - s - γ)*haar (overlap P) x y) := by
  obtain ⟨r,hr⟩ := exact_shift hg hL
  let A := fun x => residual (B x) T (P x) r
  have ha (i : I) (j : J) : Regular onSphere (fun x => A x i j) :=
    Regular.sum Finset.univ (fun l x => (B x i l-r*T i l)*P x l j) fun l _ =>
      ((regular_matrix B hb i l).sub (Regular.const _)).mul (hp _ _)
  have hw (x y : S n) : trace ((A x)ᵀ*A y) = (dot x y-s-γ)*overlap P x y := by
    unfold A overlap
    rw [cross (hs x) ht (hb x y) (he x) (he y),hr,trace_smul,smul_eq_mul,hs,sub_add_eq_sub_sub]
  have h := haar_gram A ha
  unfold haar at h ⊢
  simp only [hw,act_dot,integral_const_mul] at h
  exact h

end Quantitative.Orbit
#print axioms Quantitative.Orbit.overlap_shift
#print axioms Quantitative.Orbit.overlap_diag
