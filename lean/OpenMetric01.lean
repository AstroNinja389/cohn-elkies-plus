/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 4283–4283, 26444–26449, 4306–4495, 26935–27040, 27064–27085, 27137–27568, 27584–27693, 27764–27795, 28604–28621, 33899–33937, 29379–29400, 29560–29570.
-/
import OpenMetric00
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FunProp

set_option maxHeartbeats 800000

namespace SpherePacking
noncomputable section
open scoped InnerProductSpace
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure SphericalCode (n : ℕ) (s : ℝ) where
  points : Finset (Euclidean n)
  unit_norm : ∀ x ∈ points, ‖x‖ = 1
  inner_le : ∀ x ∈ points, ∀ y ∈ points, x ≠ y →
    ⟪x, y⟫_ℝ ≤ s

end
noncomputable section

set_option autoImplicit false

open Filter Real
open scoped Nat Topology

def factorialLogError (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) / (n : ℝ) - Real.log (n : ℝ) + 1

theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  have h :=
    (Real.tendsto_pow_log_div_mul_add_atTop
      (1 : ℝ) 0 1 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr ?_
  intro n
  simp

theorem tendsto_log_two_mul_natCast_div_natCast :
    Tendsto (fun n : ℕ =>
      Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hc := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have hs := hc.add tendsto_log_natCast_div_natCast
  have heq :
      (fun n : ℕ =>
        Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    rw [Real.log_mul (by norm_num) hn', add_div]
  simpa using hs.congr' heq

theorem tendsto_log_stirlingSeq_div_natCast :
    Tendsto
      (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ))
      atTop (nhds 0) := by
  have hlog :
      Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n))
        atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [div_eq_mul_inv] using hlog.mul hinv

theorem factorialLogError_eq (n : ℕ) (hn : n ≠ 0) :
    factorialLogError n =
      Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he : Real.exp (1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
  have hst := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' he, Real.log_exp] at hst
  have hlog : Real.log ((n : ℝ) * 2) = Real.log (2 * (n : ℝ)) := by
    rw [mul_comm]
  unfold factorialLogError
  field_simp [hn']
  nlinarith [hst, hlog]

theorem tendsto_factorialLogError :
    Tendsto factorialLogError atTop (nhds 0) := by
  have hhalf :=
    tendsto_log_two_mul_natCast_div_natCast.const_mul (1 / 2 : ℝ)
  have hsum := tendsto_log_stirlingSeq_div_natCast.add hhalf
  have heq :
      (fun n : ℕ =>
        Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
          (1 / 2 : ℝ) * (Real.log (2 * (n : ℝ)) / (n : ℝ))) =ᶠ[atTop]
        factorialLogError := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    rw [factorialLogError_eq n hn]
    ring
  simpa using hsum.congr' heq

theorem scaled_log_factorial_identity (m n : ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    Real.log (m.factorial : ℝ) / (n : ℝ) -
        ((m : ℝ) / (n : ℝ)) * Real.log (n : ℝ) =
      ((m : ℝ) / (n : ℝ)) *
        (factorialLogError m + Real.log ((m : ℝ) / (n : ℝ)) - 1) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.log_div hm' hn']
  unfold factorialLogError
  field_simp [hm', hn']
  ring_nf

theorem tendsto_scaled_log_factorial_sub
    (k : ℕ → ℕ) (u : ℝ)
    (hk : Tendsto k atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (nhds u))
    (hu : u ≠ 0) :
    Tendsto
      (fun n : ℕ =>
        Real.log ((k n).factorial : ℝ) / (n : ℝ) -
          ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
      atTop (nhds (u * Real.log u - u)) := by
  have herror :
      Tendsto (fun n : ℕ => factorialLogError (k n))
        atTop (nhds 0) :=
    tendsto_factorialLogError.comp hk
  have hlog :
      Tendsto (fun n : ℕ => Real.log ((k n : ℝ) / (n : ℝ)))
        atTop (nhds (Real.log u)) :=
    (Real.continuousAt_log hu).tendsto.comp hratio
  have hproduct :=
    hratio.mul ((herror.add hlog).sub (tendsto_const_nhds (x := (1 : ℝ))))
  have heq :
      (fun n : ℕ =>
        ((k n : ℝ) / (n : ℝ)) *
          (factorialLogError (k n) +
            Real.log ((k n : ℝ) / (n : ℝ)) - 1)) =ᶠ[atTop]
      (fun n : ℕ =>
        Real.log ((k n).factorial : ℝ) / (n : ℝ) -
          ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := by
    filter_upwards [hk.eventually (eventually_ne_atTop (0 : ℕ)),
      eventually_ne_atTop (0 : ℕ)] with n hkn hn
    exact (scaled_log_factorial_identity (k n) n hkn hn).symm
  simpa only [zero_add, mul_sub, mul_one] using hproduct.congr' heq

theorem log_add_choose_div_eq (a b n : ℕ) :
    Real.log (((a + b).choose a : ℝ)) / (n : ℝ) =
      Real.log ((a + b).factorial : ℝ) / (n : ℝ) -
        Real.log (a.factorial : ℝ) / (n : ℝ) -
        Real.log (b.factorial : ℝ) / (n : ℝ) := by
  rw [Nat.cast_add_choose ℝ]
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  ring

theorem tendsto_log_add_choose_div
    (k l : ℕ → ℕ) (u v : ℝ)
    (hk : Tendsto k atTop atTop)
    (hl : Tendsto l atTop atTop)
    (hku : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (nhds u))
    (hlv : Tendsto (fun n : ℕ => (l n : ℝ) / (n : ℝ))
      atTop (nhds v))
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ))
      atTop
      (nhds ((u + v) * Real.log (u + v) -
        u * Real.log u - v * Real.log v)) := by
  have hsum : Tendsto (fun n : ℕ => k n + l n) atTop atTop := by
    apply tendsto_atTop_mono (f := k)
    · intro n
      omega
    · exact hk
  have hsumratio :
      Tendsto (fun n : ℕ => ((k n + l n : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds (u + v)) := by
    simpa only [Nat.cast_add, add_div] using hku.add hlv
  have htotal :=
    tendsto_scaled_log_factorial_sub (fun n => k n + l n)
      (u + v) hsum hsumratio (ne_of_gt (add_pos hu hv))
  have hfirst := tendsto_scaled_log_factorial_sub k u hk hku hu.ne'
  have hsecond := tendsto_scaled_log_factorial_sub l v hl hlv hv.ne'
  have hcomb := (htotal.sub hfirst).sub hsecond
  have heq :
      (fun n : ℕ =>
        (Real.log ((k n + l n).factorial : ℝ) / (n : ℝ) -
          (((k n + l n : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) -
          (Real.log ((k n).factorial : ℝ) / (n : ℝ) -
            ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) -
          (Real.log ((l n).factorial : ℝ) / (n : ℝ) -
            ((l n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) =ᶠ[atTop]
  (fun n : ℕ =>
        Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ)) := by
    apply Eventually.of_forall
    intro n
    change _ = Real.log (((k n + l n).choose (k n) : ℝ)) / (n : ℝ)
    rw [log_add_choose_div_eq]
    push_cast
    ring
  have hlimit :
      ((u + v) * Real.log (u + v) - (u + v)) -
          (u * Real.log u - u) - (v * Real.log v - v) =
        (u + v) * Real.log (u + v) -
          u * Real.log u - v * Real.log v := by
    ring
  rw [← hlimit]
  exact hcomb.congr' heq

end
noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem mvPolynomial_pderiv_commute
    {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      simp [Pi.single_apply, hp]
      split <;> split <;> simp_all <;> ring

def directionalDerivative (n : ℕ) (x : Euclidean n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, x i • (MvPolynomial.pderiv i).toLinearMap

@[simp] theorem directionalDerivative_apply
    (n : ℕ) (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x p =
      ∑ i : Fin n, x i • MvPolynomial.pderiv i p := by
  simp [directionalDerivative]

def directionalDerivation (n : ℕ) (x : Euclidean n) :
    Derivation ℝ (MvPolynomial (Fin n) ℝ)
      (MvPolynomial (Fin n) ℝ) :=
  ∑ i : Fin n, x i • MvPolynomial.pderiv i

@[simp] theorem directionalDerivation_apply
    (n : ℕ) (x : Euclidean n) (p : MvPolynomial (Fin n) ℝ) :
    directionalDerivation n x p = directionalDerivative n x p := by
  classical
  have hsum (s : Finset (Fin n)) :
      (∑ i ∈ s, x i • MvPolynomial.pderiv i) p =
        ∑ i ∈ s, x i • MvPolynomial.pderiv i p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp [ha, Derivation.add_apply, Derivation.smul_apply, ih]
  simpa [directionalDerivation, directionalDerivative_apply] using
    hsum Finset.univ

theorem directionalDerivative_mul
    {n : ℕ} (x : Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    directionalDerivative n x (p * q) =
      directionalDerivative n x p * q +
        p * directionalDerivative n x q := by
  have h := (directionalDerivation n x).leibniz p q
  rw [directionalDerivation_apply, directionalDerivation_apply,
    directionalDerivation_apply] at h
  calc
    directionalDerivative n x (p * q) =
        p * directionalDerivative n x q +
          q * directionalDerivative n x p := by
            simpa [smul_eq_mul] using h
    _ = directionalDerivative n x p * q +
          p * directionalDerivative n x q := by
            ring

def axisPolynomial (n : ℕ) (x : Euclidean n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i

@[simp] theorem pderiv_axisPolynomial
    {n : ℕ} (x : Euclidean n) (i : Fin n) :
    MvPolynomial.pderiv i (axisPolynomial n x) =
      MvPolynomial.C (x i) := by
  classical
  simp [axisPolynomial, Pi.single_apply]

theorem directionalDerivative_axisPolynomial
    {n : ℕ} (x y : Euclidean n) :
    directionalDerivative n x (axisPolynomial n y) =
      MvPolynomial.C ⟪x, y⟫_ℝ := by
  classical
  calc
    directionalDerivative n x (axisPolynomial n y) =
        ∑ i : Fin n, x i • MvPolynomial.C (y i) := by
          simp
    _ = ∑ i : Fin n, MvPolynomial.C (x i * y i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul]
    _ = MvPolynomial.C (∑ i : Fin n, x i * y i) := by
          rw [map_sum]
    _ = MvPolynomial.C ⟪x, y⟫_ℝ := by
          simp [PiLp.inner_apply, mul_comm]

theorem pderiv_directionalDerivative
    {n : ℕ} (x : Euclidean n) (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (directionalDerivative n x p) =
      directionalDerivative n x (MvPolynomial.pderiv i p) := by
  classical
  simp only [directionalDerivative_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(MvPolynomial.pderiv i).map_smul,
    mvPolynomial_pderiv_commute i j p]

theorem directionalDerivative_isHomogeneous
    {n k : ℕ} (x : Euclidean n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) :
    (directionalDerivative n x p).IsHomogeneous (k - 1) := by
  rw [directionalDerivative_apply]
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ (k - 1)
  intro i hi
  change x i • MvPolynomial.pderiv i p ∈
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k - 1)
  exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k - 1)).smul_mem
    (x i) hp.pderiv

theorem axisPolynomial_isHomogeneous
    {n : ℕ} (x : Euclidean n) :
    (axisPolynomial n x).IsHomogeneous 1 := by
  unfold axisPolynomial
  apply MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
  intro i hi
  simpa using
    (MvPolynomial.isHomogeneous_C (Fin n) (x i)).mul
      (MvPolynomial.isHomogeneous_X ℝ i)

namespace Fischer

abbrev MultiIndex (n : ℕ) := Fin n →₀ ℕ

def degreeIndices (n m : ℕ) : Finset (MultiIndex n) :=
  Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m

abbrev DegreeIndex (n m : ℕ) := ↥(degreeIndices n m)

abbrev Homogeneous (n m : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℝ m

abbrev CoefficientSpace (n m : ℕ) :=
  EuclideanSpace ℝ (DegreeIndex n m)

@[simp] theorem mem_degreeIndices {n m : ℕ} (a : MultiIndex n) :
    a ∈ degreeIndices n m ↔ a.degree = m := by
  simp [degreeIndices, Finset.mem_finsuppAntidiag,
    Finsupp.degree_eq_sum]

def multiFactorial {n : ℕ} (a : MultiIndex n) : ℝ :=
  ∏ i : Fin n, (a i).factorial

theorem multiFactorial_pos {n : ℕ} (a : MultiIndex n) :
    0 < multiFactorial a := by
  unfold multiFactorial
  exact Finset.prod_pos fun i hi => by
    exact_mod_cast Nat.factorial_pos (a i)

theorem multiFactorial_add_single {n : ℕ}
    (a : MultiIndex n) (i : Fin n) :
    multiFactorial (a + Finsupp.single i 1) =
      ((a i + 1 : ℕ) : ℝ) * multiFactorial a := by
  classical
  unfold multiFactorial
  calc
    (∏ j : Fin n,
      (((a + (Finsupp.single i 1 : MultiIndex n)) j).factorial : ℝ)) =
        ∏ j : Fin n,
          ((if j = i then ((a i + 1 : ℕ) : ℝ) else 1) *
            ((a j).factorial : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : j = i
      · subst j
        simp [Nat.factorial_succ]
      · simp [h]
    _ = (∏ j : Fin n,
          if j = i then ((a i + 1 : ℕ) : ℝ) else 1) *
          ∏ j : Fin n, ((a j).factorial : ℝ) := by
      rw [Finset.prod_mul_distrib]
    _ = ((a i + 1 : ℕ) : ℝ) *
          (∏ j : Fin n, ((a j).factorial : ℝ)) := by simp

theorem coeff_pderiv (n : ℕ) (i : Fin n) (a : MultiIndex n)
    (p : MvPolynomial (Fin n) ℝ) :
    AddMonoidAlgebra.coeff (MvPolynomial.pderiv i p) a =
      ((a i + 1 : ℕ) : ℝ) *
        AddMonoidAlgebra.coeff p (a + Finsupp.single i 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
      rw [MvPolynomial.pderiv_monomial,
        MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hb : b i = 0
      · have hne : b ≠ a + Finsupp.single i 1 := by
          intro heq
          have hi := congrArg (fun d : MultiIndex n => d i) heq
          simp [hb] at hi
        simp [hb, hne]
      · by_cases hba : b - Finsupp.single i 1 = a
        · have hshift : b = a + Finsupp.single i 1 := by
            have hcancel := Finsupp.sub_add_single_one_cancel hb
            rw [hba] at hcancel
            exact hcancel.symm
          subst b
          simp
          ring
        · have hne : b ≠ a + Finsupp.single i 1 := by
            intro heq
            apply hba
            rw [heq]
            ext j
            by_cases hji : j = i
            · subst j
              simp
            · simp
          simp [hba, hne]
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.coeff_add, hp, hq]
      ring

def polynomialInner (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  Finsupp.sum (AddMonoidAlgebra.coeff p) fun a c =>
    multiFactorial a * c * AddMonoidAlgebra.coeff q a

@[simp] theorem polynomialInner_monomial (n : ℕ)
    (a : MultiIndex n) (c : ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (MvPolynomial.monomial a c) q =
      multiFactorial a * c * AddMonoidAlgebra.coeff q a := by
  unfold polynomialInner
  rw [MvPolynomial.sum_monomial_eq]
  simp

theorem polynomialInner_add_left (n : ℕ)
    (p q r : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (p + q) r =
      polynomialInner n p r + polynomialInner n q r := by
  unfold polynomialInner
  apply Finsupp.sum_add_index'
  · intro a
    ring
  · intro a b c
    ring

theorem polynomialInner_add_right (n : ℕ)
    (p q r : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (q + r) =
      polynomialInner n p q + polynomialInner n p r := by
  unfold polynomialInner
  simp only [MvPolynomial.sum_def, MvPolynomial.coeff_add]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

theorem polynomialInner_comm (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p q = polynomialInner n q p := by
  classical
  unfold polynomialInner
  rw [MvPolynomial.sum_def, MvPolynomial.sum_def]
  calc
    (∑ a ∈ p.support,
      multiFactorial a *
        AddMonoidAlgebra.coeff p a * AddMonoidAlgebra.coeff q a) =
      ∑ a ∈ p.support ∪ q.support,
        multiFactorial a *
          AddMonoidAlgebra.coeff p a * AddMonoidAlgebra.coeff q a := by
          apply Finset.sum_subset Finset.subset_union_left
          intro a ha hnot
          have hzero : AddMonoidAlgebra.coeff p a = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          simp [hzero]
    _ = ∑ a ∈ q.support ∪ p.support,
        multiFactorial a *
          AddMonoidAlgebra.coeff q a * AddMonoidAlgebra.coeff p a := by
          rw [Finset.union_comm]
          apply Finset.sum_congr rfl
          intro a ha
          ring
    _ = ∑ a ∈ q.support,
        multiFactorial a *
          AddMonoidAlgebra.coeff q a * AddMonoidAlgebra.coeff p a := by
          symm
          apply Finset.sum_subset Finset.subset_union_left
          intro a ha hnot
          have hzero : AddMonoidAlgebra.coeff q a = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          simp [hzero]

theorem polynomialInner_self_nonneg (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ polynomialInner n p p := by
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  apply Finset.sum_nonneg
  intro a ha
  calc
    0 ≤ multiFactorial a *
        (AddMonoidAlgebra.coeff p a) ^ 2 :=
      mul_nonneg (multiFactorial_pos a).le
        (sq_nonneg (AddMonoidAlgebra.coeff p a))
    _ = multiFactorial a *
        AddMonoidAlgebra.coeff p a * AddMonoidAlgebra.coeff p a := by
      ring

theorem polynomialInner_self_pos (n : ℕ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    0 < polynomialInner n p p := by
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  apply Finset.sum_pos
  · intro a ha
    have hcoeff : AddMonoidAlgebra.coeff p a ≠ 0 :=
      MvPolynomial.mem_support_iff.mp ha
    calc
      0 < multiFactorial a *
          (AddMonoidAlgebra.coeff p a) ^ 2 :=
        mul_pos (multiFactorial_pos a)
          (sq_pos_of_ne_zero hcoeff)
      _ = multiFactorial a *
          AddMonoidAlgebra.coeff p a * AddMonoidAlgebra.coeff p a := by
        ring
  · exact MvPolynomial.support_nonempty.mpr hp

@[simp] theorem polynomialInner_self_eq_zero (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    exact (ne_of_gt (polynomialInner_self_pos n hp)) h
  · rintro rfl
    simp [polynomialInner]

theorem polynomialInner_smul_left (n : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (c • p) q = c * polynomialInner n p q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a d =>
      rw [MvPolynomial.smul_monomial,
        polynomialInner_monomial, polynomialInner_monomial]
      change
        multiFactorial a * (c * d) * AddMonoidAlgebra.coeff q a =
          c * (multiFactorial a * d * AddMonoidAlgebra.coeff q a)
      ring
  | add p q hp hq =>
      rw [smul_add, polynomialInner_add_left,
        polynomialInner_add_left, hp, hq]
      ring

theorem polynomialInner_smul_right (n : ℕ) (c : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (c • q) = c * polynomialInner n p q := by
  unfold polynomialInner
  simp only [MvPolynomial.sum_def, MvPolynomial.coeff_smul,
    smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem polynomialInner_sum_left {ι : Type*} (n : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (∑ i ∈ s, f i) q =
      ∑ i ∈ s, polynomialInner n (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialInner, MvPolynomial.sum_def]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, polynomialInner_add_left,
        ih, Finset.sum_insert hi]

theorem polynomialInner_sum_right {ι : Type*} (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    polynomialInner n p (∑ i ∈ s, f i) =
      ∑ i ∈ s, polynomialInner n p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialInner, MvPolynomial.sum_def]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, polynomialInner_add_right,
        ih, Finset.sum_insert hi]

theorem polynomialInner_X_mul (n : ℕ) (i : Fin n)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (MvPolynomial.X i * p) q =
      polynomialInner n p (MvPolynomial.pderiv i q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      have hmono :
          MvPolynomial.X i * MvPolynomial.monomial a c =
            MvPolynomial.monomial (Finsupp.single i 1 + a) c := by
        simpa using
          (MvPolynomial.monomial_single_add
            (R := ℝ) (n := i) (e := 1) (s := a) (a := c)).symm
      have hshift :
          Finsupp.single i 1 + a = a + Finsupp.single i 1 :=
        add_comm _ _
      rw [hmono, polynomialInner_monomial,
        polynomialInner_monomial, coeff_pderiv, hshift,
        multiFactorial_add_single]
      ring
  | add p q hp hq =>
      rw [mul_add, polynomialInner_add_left,
        polynomialInner_add_left, hp, hq]

theorem polynomialInner_radial_laplacian (n : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n
        ((∑ i : Fin n, MvPolynomial.X i ^ 2) * p) q =
      polynomialInner n p
        (∑ i : Fin n,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
  classical
  calc
    polynomialInner n
        ((∑ i : Fin n, MvPolynomial.X i ^ 2) * p) q =
      polynomialInner n
        (∑ i : Fin n, MvPolynomial.X i ^ 2 * p) q := by
          rw [Finset.sum_mul]
    _ = ∑ i : Fin n,
        polynomialInner n (MvPolynomial.X i ^ 2 * p) q := by
          simpa using polynomialInner_sum_left n
            Finset.univ (fun i : Fin n =>
              MvPolynomial.X i ^ 2 * p) q
    _ = ∑ i : Fin n,
        polynomialInner n p
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [pow_two, mul_assoc, polynomialInner_X_mul,
            polynomialInner_X_mul]
    _ = polynomialInner n p
        (∑ i : Fin n,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
          simpa using
            (polynomialInner_sum_right n p Finset.univ
              (fun i : Fin n =>
                MvPolynomial.pderiv i
                  (MvPolynomial.pderiv i q))).symm

theorem polynomialInner_axis_directional (n : ℕ)
    (x : SpherePacking.Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    polynomialInner n (SpherePacking.axisPolynomial n x * p) q =
      polynomialInner n p
        (SpherePacking.directionalDerivative n x q) := by
  classical
  rw [SpherePacking.axisPolynomial,
    SpherePacking.directionalDerivative_apply]
  calc
    polynomialInner n
        ((∑ i : Fin n,
          MvPolynomial.C (x i) * MvPolynomial.X i) * p) q =
      polynomialInner n
        (∑ i : Fin n,
          MvPolynomial.C (x i) *
            (MvPolynomial.X i * p)) q := by
          rw [Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i : Fin n,
        polynomialInner n
          (MvPolynomial.C (x i) *
            (MvPolynomial.X i * p)) q := by
          simpa using polynomialInner_sum_left n
            Finset.univ (fun i : Fin n =>
              MvPolynomial.C (x i) *
                (MvPolynomial.X i * p)) q
    _ = ∑ i : Fin n,
        polynomialInner n p
          (x i • MvPolynomial.pderiv i q) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [MvPolynomial.C_mul', polynomialInner_smul_left,
            polynomialInner_smul_right, polynomialInner_X_mul]
    _ = polynomialInner n p
        (∑ i : Fin n,
          x i • MvPolynomial.pderiv i q) := by
          simpa using
            (polynomialInner_sum_right n p Finset.univ
              (fun i : Fin n =>
                x i • MvPolynomial.pderiv i q)).symm

def coefficientEmbedding (n m : ℕ) :
    Homogeneous n m →ₗ[ℝ] CoefficientSpace n m where
  toFun p :=
    WithLp.toLp 2 fun a : DegreeIndex n m =>
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)
  map_add' p q := by
    ext a
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
          AddMonoidAlgebra.coeff ((p : MvPolynomial (Fin n) ℝ) +
              (q : MvPolynomial (Fin n) ℝ)) (a : MultiIndex n) =
        Real.sqrt (multiFactorial (a : MultiIndex n)) *
            AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) +
          Real.sqrt (multiFactorial (a : MultiIndex n)) *
            AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)
    rw [MvPolynomial.coeff_add]
    ring
  map_smul' c p := by
    ext a
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        AddMonoidAlgebra.coeff (c • (p : MvPolynomial (Fin n) ℝ)) (a : MultiIndex n) =
      c *
        (Real.sqrt (multiFactorial (a : MultiIndex n)) *
          AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))
    rw [MvPolynomial.coeff_smul]
    change
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        (c * AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) =
      c *
        (Real.sqrt (multiFactorial (a : MultiIndex n)) *
          AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n))
    ring

@[simp] theorem coefficientEmbedding_apply (n m : ℕ)
    (p : Homogeneous n m) (a : DegreeIndex n m) :
    coefficientEmbedding n m p a =
      Real.sqrt (multiFactorial (a : MultiIndex n)) *
        AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) := rfl

theorem coefficientEmbedding_injective (n m : ℕ) :
    Function.Injective (coefficientEmbedding n m) := by
  intro p q hp
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = m
  · have hamem : a ∈ degreeIndices n m :=
      (mem_degreeIndices a).mpr ha
    let b : DegreeIndex n m := ⟨a, hamem⟩
    have hcoord := congrArg
      (fun v : CoefficientSpace n m => v b) hp
    have hroot : Real.sqrt (multiFactorial a) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (multiFactorial_pos a))
    apply mul_left_cancel₀ hroot
    exact hcoord
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero p.property ha,
      MvPolynomial.IsHomogeneous.coeff_eq_zero q.property ha]

def homogeneousInner (n m : ℕ)
    (p q : Homogeneous n m) : ℝ :=
  @inner ℝ (CoefficientSpace n m) _
    (coefficientEmbedding n m p) (coefficientEmbedding n m q)

theorem homogeneousInner_eq_sum (n m : ℕ)
    (p q : Homogeneous n m) :
    homogeneousInner n m p q =
      ∑ a : DegreeIndex n m,
        multiFactorial (a : MultiIndex n) *
          AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) *
          AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) := by
  unfold homogeneousInner
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, coefficientEmbedding_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hw : 0 ≤ multiFactorial (a : MultiIndex n) :=
    (multiFactorial_pos (a : MultiIndex n)).le
  calc
    (Real.sqrt (multiFactorial (a : MultiIndex n)) *
      AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) *
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n)) =
      (Real.sqrt (multiFactorial (a : MultiIndex n)) *
        Real.sqrt (multiFactorial (a : MultiIndex n))) *
      AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) *
      AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) (a : MultiIndex n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hw]

theorem homogeneousInner_eq_polynomialInner (n m : ℕ)
    (p q : Homogeneous n m) :
    homogeneousInner n m p q =
      polynomialInner n
        (p : MvPolynomial (Fin n) ℝ)
        (q : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [homogeneousInner_eq_sum]
  unfold polynomialInner
  rw [MvPolynomial.sum_def]
  change
    (∑ a : DegreeIndex n m,
      (fun b : MultiIndex n =>
        multiFactorial b *
          AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) b *
          AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) b)
        (a : MultiIndex n)) = _
  rw [Finset.sum_coe_sort (degreeIndices n m)
    (fun b : MultiIndex n =>
      multiFactorial b *
        AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) b *
        AddMonoidAlgebra.coeff (q : MvPolynomial (Fin n) ℝ) b)]
  symm
  apply Finset.sum_subset
  · intro a ha
    apply (mem_degreeIndices a).mpr
    by_contra hdeg
    exact (MvPolynomial.mem_support_iff.mp ha)
      (MvPolynomial.IsHomogeneous.coeff_eq_zero p.property hdeg)
  · intro a ha hnot
    have hzero :
        AddMonoidAlgebra.coeff (p : MvPolynomial (Fin n) ℝ) a = 0 :=
      MvPolynomial.notMem_support_iff.mp hnot
    rw [hzero]
    ring

@[implicit_reducible] def homogeneousInnerCore (n m : ℕ) :
    InnerProductSpace.Core ℝ (Homogeneous n m) where
  inner p q := homogeneousInner n m p q
  conj_inner_symm p q := by
    change
      (starRingEnd ℝ)
          (@inner ℝ (CoefficientSpace n m) _
            (coefficientEmbedding n m q)
            (coefficientEmbedding n m p)) =
        @inner ℝ (CoefficientSpace n m) _
          (coefficientEmbedding n m p)
          (coefficientEmbedding n m q)
    simpa using real_inner_comm
      (coefficientEmbedding n m p) (coefficientEmbedding n m q)
  re_inner_nonneg p := by
    change
      0 ≤ @inner ℝ (CoefficientSpace n m) _
        (coefficientEmbedding n m p)
        (coefficientEmbedding n m p)
    exact real_inner_self_nonneg
  add_left p q r := by
    unfold homogeneousInner
    rw [map_add, inner_add_left]
  smul_left p q c := by
    unfold homogeneousInner
    rw [map_smul, real_inner_smul_left]
    simp
  definite p hp := by
    change
      @inner ℝ (CoefficientSpace n m) _
        (coefficientEmbedding n m p)
        (coefficientEmbedding n m p) = 0 at hp
    have hzero : coefficientEmbedding n m p = 0 :=
      (inner_self_eq_zero.mp hp)
    apply coefficientEmbedding_injective n m
    simpa using hzero

@[implicit_reducible] def embeddingInnerCore
    {F E : Type*} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : F →ₗ[ℝ] E) (hf : Function.Injective f) :
    InnerProductSpace.Core ℝ F where
  inner p q := @inner ℝ E _ (f p) (f q)
  conj_inner_symm p q := by
    change
      (starRingEnd ℝ) (@inner ℝ E _ (f q) (f p)) =
        @inner ℝ E _ (f p) (f q)
    simpa using real_inner_comm (f p) (f q)
  re_inner_nonneg p := by
    change 0 ≤ @inner ℝ E _ (f p) (f p)
    exact real_inner_self_nonneg
  add_left p q r := by
    change
      @inner ℝ E _ (f (p + q)) (f r) =
        @inner ℝ E _ (f p) (f r) +
          @inner ℝ E _ (f q) (f r)
    rw [map_add, inner_add_left]
  smul_left p q c := by
    change
      @inner ℝ E _ (f (c • p)) (f q) =
        (starRingEnd ℝ) c * @inner ℝ E _ (f p) (f q)
    rw [map_smul, real_inner_smul_left]
    simp
  definite p hp := by
    change @inner ℝ E _ (f p) (f p) = 0 at hp
    have hzero : f p = 0 := inner_self_eq_zero.mp hp
    apply hf
    simpa using hzero

end Fischer
theorem fischer_polynomialInner_zero_right
    (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n p 0 = 0 := by
  simp [Fischer.polynomialInner]

theorem fischer_polynomialInner_sub_left
    (n : ℕ) (p q r : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n (p - q) r =
      Fischer.polynomialInner n p r -
        Fischer.polynomialInner n q r := by
  rw [sub_eq_add_neg, Fischer.polynomialInner_add_left]
  have hneg :
      Fischer.polynomialInner n (-q) r =
        -Fischer.polynomialInner n q r := by
    simpa using Fischer.polynomialInner_smul_left n (-1 : ℝ) q r
  rw [hneg]
  ring

namespace HarmonicCoordinateOperators
theorem adjoint_comp_self_of_inner
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (c : ℝ)
    (h : ∀ p q : E, ⟪A p, A q⟫_ℝ = c * ⟪p, q⟫_ℝ) :
    A.adjoint.comp A = c • LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  change ⟪q, A.adjoint (A p)⟫_ℝ = ⟪q, c • p⟫_ℝ
  rw [LinearMap.adjoint_inner_right, h, real_inner_smul_right]

def normalizedChannelIsometry
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗ[ℝ] F) (c : ℝ) (hc : 0 < c)
    (h : ∀ p q : E, ⟪A p, A q⟫_ℝ = c * ⟪p, q⟫_ℝ) :
    E →ₗᵢ[ℝ] F := by
  have hroot : Real.sqrt c ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hc)
  refine ((Real.sqrt c)⁻¹ • A).isometryOfInner ?_
  intro p q
  change
    ⟪(Real.sqrt c)⁻¹ • A p,
      (Real.sqrt c)⁻¹ • A q⟫_ℝ = ⟪p, q⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, h]
  calc
    (Real.sqrt c)⁻¹ *
        ((Real.sqrt c)⁻¹ * (c * ⟪p, q⟫_ℝ)) =
      (c / (Real.sqrt c) ^ 2) * ⟪p, q⟫_ℝ := by
        field_simp
    _ = ⟪p, q⟫_ℝ := by
      rw [Real.sq_sqrt hc.le]
      simp [ne_of_gt hc]

end HarmonicCoordinateOperators
end
noncomputable section

set_option autoImplicit false

open Filter Real
open scoped Nat Topology

theorem tendsto_nat_sequence_sub_cast_div
    (N : ℕ → ℕ) (c : ℕ) (u : ℝ)
    (hN : Tendsto N atTop atTop)
    (hNu : Tendsto (fun n : ℕ => (N n : ℝ) / (n : ℝ))
      atTop (nhds u)) :
    Tendsto (fun n : ℕ => ((N n - c : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds u) := by
  have hsub := hNu.sub (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
  have heq :
      (fun n : ℕ => (N n : ℝ) / (n : ℝ) - (c : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => ((N n - c : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [hN.eventually (eventually_ge_atTop c)] with n hn
    rw [Nat.cast_sub hn, sub_div]
  simpa using hsub.congr' heq

theorem tendsto_natCast_div_self :
    Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
  have heq :
      (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact (div_self hn').symm
  exact tendsto_const_nhds.congr' heq

#print axioms tendsto_natCast_div_self

end
end SpherePacking
