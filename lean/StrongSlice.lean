import StrongCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Conditional integration on the equator in dimension 2m+4.
Normalizing constants are kept outside the slice integral. -/
noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Code

def integrand (m n : ℕ) (t u z : ℝ) :=
  (1-z^2)^m * trunc m n (latitude t u z)

def slice (m n : ℕ) (t u : ℝ) :=
  ∫ z in Icc (-1 : ℝ) 1, integrand m n t u z

variable {s ε a t u : ℝ} {m n : ℕ}

theorem continuous_trunc (m n : ℕ) : Continuous (trunc m n) := by
  unfold trunc
  exact (continuous_finsetSum _ fun i _ => (continuous_id.pow 2).pow i).pow m

theorem continuous_integrand (m n : ℕ) (t u : ℝ) : Continuous (integrand m n t u) := by
  have hc : Continuous (latitude t u) := continuous_const.add (continuous_const.mul continuous_id)
  exact ((continuous_const.sub (continuous_id.pow 2)).pow m).mul
    ((continuous_trunc m n).comp hc)

theorem integrand_nn {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 ≤ integrand m n t u z := by
  unfold integrand trunc
  rw [← side_sq hz]
  positivity

theorem slice_nn (m n : ℕ) (t u : ℝ) : 0 ≤ slice m n t u :=
  setIntegral_nonneg measurableSet_Icc (fun _ hz => integrand_nn hz)

theorem slice_symm (m n : ℕ) (t u : ℝ) : slice m n t u = slice m n u t := by
  have he : latitude t u = latitude u t := by
    funext z; unfold latitude; ring
  simp only [slice, integrand, he]

theorem slice_upper (m n : ℕ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    (1-t^2)^m * slice m n t u ≤ 2 := by
  unfold slice
  rw [← integral_const_mul]
  have hc : Continuous (fun z => (1-t^2)^m * integrand m n t u z) :=
    continuous_const.mul (continuous_integrand m n t u)
  refine (setIntegral_mono_on hc.integrableOn_Icc
    (continuous_const (y := (1:ℝ))).integrableOn_Icc measurableSet_Icc ?_).trans ?_
  · intro z hz
    unfold integrand
    rw [← mul_assoc]
    exact conditional_upper m n ht hu hz
  · rw [setIntegral_const, volume_real_Icc, smul_eq_mul]; norm_num

theorem Cutoff.slice_min (h : Cutoff m n s ε) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u ≤ 1) :
    ε/2 ≤ (1-(min s t)^2)^m * slice m n t u := by
  obtain ⟨b,hb,hb',hg⟩ := h.lower ht htu hu
  let c := (1-(min s t)^2)^m
  have he := h.pos
  have hc : 0 ≤ c := by
    have hh := le_min h.low ht
    have hh' := (min_le_right s t).trans (htu.trans hu)
    exact pow_nonneg (by nlinarith) _
  let f (z : ℝ) := c * integrand m n t u z
  have hf : Continuous f := continuous_const.mul (continuous_integrand m n t u)
  have hsub : Icc b (b+ε) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  unfold slice
  rw [← integral_const_mul]
  calc
    ε/2 = ∫ _z in Icc b (b+ε), (1/2:ℝ) := by
      rw [setIntegral_const, volume_real_Icc, smul_eq_mul, max_eq_left (by linarith)]
      ring
    _ ≤ ∫ z in Icc b (b+ε), f z := by
      refine setIntegral_mono_on continuous_const.integrableOn_Icc hf.integrableOn_Icc
        measurableSet_Icc fun z hz => ?_
      unfold f integrand
      rw [← mul_assoc]
      exact hg z hz
    _ ≤ ∫ z in Icc (-1 : ℝ) 1, f z := by
      refine setIntegral_mono_set hf.integrableOn_Icc ?_ (Filter.Eventually.of_forall hsub)
      exact (ae_restrict_mem measurableSet_Icc).mono fun z hz =>
        mul_nonneg hc (integrand_nn hz)

theorem Cutoff.slice_lower (h : Cutoff m n s ε) (ha : 0 ≤ a)
    (hs : a ≤ s) (ht : a ≤ t) (ht' : t ≤ 1) (hu : a ≤ u) (hu' : u ≤ 1) :
    ε/2 ≤ (1-a^2)^m * slice m n t u := by
  have hl {v w : ℝ} (hv : a ≤ v) (hw : v ≤ w) (hw' : w ≤ 1) :
      ε/2 ≤ (1-a^2)^m * slice m n v w := by
    have hh := le_min hs hv
    have hh' := (min_le_right s v).trans (hw.trans hw')
    refine (h.slice_min (ha.trans hv) hw hw').trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by nlinarith) (by nlinarith) m) (slice_nn _ _ _ _)
  rcases le_total t u with htu | htu
  · exact hl ht htu hu'
  · rw [slice_symm]; exact hl hu htu ht'

end Quantitative.Code
#print axioms Quantitative.Code.slice_nn
#print axioms Quantitative.Code.slice_upper
#print axioms Quantitative.Code.Cutoff.slice_lower
