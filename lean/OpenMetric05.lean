/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 53049–55051, 55102–55207, 55253–55274.
-/
import OpenMetric04
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Matrix Topology

namespace HigherHierarchyBoxSpectral

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherChannel

abbrev BoxVertex (r m : ℕ) := Fin (r + 1) → Fin (m + 1)

def nextVertex {r m : ℕ} (v : BoxVertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) : BoxVertex r m :=
  Function.update v i ⟨(v i).val + 1, by omega⟩

def forwardMatrix {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
  fun v w =>
    ∑ i : Fin (r + 1),
      if h : (v i).val < m then
        if w = nextVertex v i h then edge v i else 0
      else 0

def adjacencyMatrix {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
  forwardMatrix edge + (forwardMatrix edge)ᵀ

theorem adjacencyMatrix_transpose {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (adjacencyMatrix edge)ᵀ = adjacencyMatrix edge := by
  simp [adjacencyMatrix, add_comm]

theorem boxVertex_card (r m : ℕ) :
    Fintype.card (BoxVertex r m) = (m + 1) ^ (r + 1) := by
  simp

theorem upperFace_card {r m : ℕ} (i : Fin (r + 1)) :
    ((Finset.univ : Finset (BoxVertex r m)).filter
      (fun v => v i = Fin.last m)).card = (m + 1) ^ r := by
  classical
  simpa using
    (Fintype.card_filter_piFinset_const_eq_of_mem
      (Finset.univ : Finset (Fin (m + 1))) i
        (Finset.mem_univ (Fin.last m)))

theorem forwardFace_card {r m : ℕ} (i : Fin (r + 1)) :
    ((Finset.univ : Finset (BoxVertex r m)).filter
      (fun v => (v i).val < m)).card = m * (m + 1) ^ r := by
  classical
  have hcomplement :
      ((Finset.univ : Finset (BoxVertex r m)).filter
        (fun v => v i = Fin.last m)).card +
        ((Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => ¬ v i = Fin.last m)).card =
          (Finset.univ : Finset (BoxVertex r m)).card :=
    Finset.card_filter_add_card_filter_not _
  have hfilter :
      (Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => ¬ v i = Fin.last m) =
        (Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => (v i).val < m) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hle := (v i).isLt
      have hval : (v i).val ≠ m := by
        intro heq
        exact hne (Fin.ext heq)
      omega
    · intro hlt heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
  rw [upperFace_card, hfilter] at hcomplement
  have hfull :
      (Finset.univ : Finset (BoxVertex r m)).card =
        (m + 1) ^ (r + 1) := boxVertex_card r m
  rw [hfull] at hcomplement
  have hfactor :
      (m + 1) ^ (r + 1) =
        (m + 1) ^ r + m * (m + 1) ^ r := by
    rw [pow_succ]
    ring
  omega

theorem forwardMatrix_sum {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
      forwardMatrix edge v w) =
      ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0 := by
  classical
  unfold forwardMatrix
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (v i).val < m
  · simp [h]
  · simp [h]

theorem adjacencyMatrix_sum {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
      adjacencyMatrix edge v w) =
      2 * ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0 := by
  classical
  have htranspose :
      (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
        (forwardMatrix edge)ᵀ v w) =
        ∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
          forwardMatrix edge v w := by
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  simp_rw [adjacencyMatrix, Matrix.add_apply]
  simp_rw [Finset.sum_add_distrib]
  rw [htranspose, forwardMatrix_sum]
  ring

def constantRayleigh {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) : ℝ :=
  (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
    adjacencyMatrix edge v w) /
      (Fintype.card (BoxVertex r m) : ℝ)

theorem constantRayleigh_eq {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    constantRayleigh edge =
      (2 * ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0) /
          (Fintype.card (BoxVertex r m) : ℝ) := by
  rw [constantRayleigh, adjacencyMatrix_sum]

theorem forwardFace_sum {r m : ℕ}
    (i : Fin (r + 1)) (c : ℝ) :
    (∑ v : BoxVertex r m,
      if (v i).val < m then c else 0) =
        (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r * c := by
  classical
  have hterm (v : BoxVertex r m) :
      (if (v i).val < m then c else 0) =
        (if (v i).val < m then (1 : ℝ) else 0) * c := by
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Finset.sum_boole]
  rw [forwardFace_card]
  norm_cast

theorem constantRayleigh_const {r m : ℕ}
    (weight : Fin (r + 1) → ℝ) :
    constantRayleigh (fun _ : BoxVertex r m => weight) =
      (2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i := by
  rw [constantRayleigh_eq, boxVertex_card]
  rw [Finset.sum_comm]
  simp_rw [forwardFace_sum]
  rw [← Finset.mul_sum]
  push_cast
  have hbase : (m : ℝ) + 1 ≠ 0 := by positivity
  have hpower : ((m : ℝ) + 1) ^ r ≠ 0 :=
    pow_ne_zero _ hbase
  rw [pow_succ]
  field_simp

theorem constantRayleigh_tendsto {r m : ℕ}
    (edge : ℕ → BoxVertex r m → Fin (r + 1) → ℝ)
    (weight : Fin (r + 1) → ℝ)
    (hlimit : ∀ (v : BoxVertex r m) (i : Fin (r + 1)),
      Tendsto (fun n : ℕ => edge n v i) atTop (𝓝 (weight i))) :
    Tendsto (fun n : ℕ => constantRayleigh (edge n))
      atTop
      (𝓝 ((2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i)) := by
  classical
  have hsum :
      Tendsto
        (fun n : ℕ =>
          ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
            if (v i).val < m then edge n v i else 0)
        atTop
        (𝓝 (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
          if (v i).val < m then weight i else 0)) := by
    apply tendsto_finsetSum
    intro v _
    apply tendsto_finsetSum
    intro i _
    by_cases h : (v i).val < m
    · simpa [h] using hlimit v i
    · simp [h]
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  have hquotient :
      Tendsto
        (fun n : ℕ =>
          (2 * (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
            if (v i).val < m then edge n v i else 0)) /
              (Fintype.card (BoxVertex r m) : ℝ))
        atTop
        (𝓝 ((2 * (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
          if (v i).val < m then weight i else 0)) /
            (Fintype.card (BoxVertex r m) : ℝ))) :=
    (htwo.mul hsum).div_const
      (Fintype.card (BoxVertex r m) : ℝ)
  have hresult :
      Tendsto (fun n : ℕ => constantRayleigh (edge n)) atTop
        (𝓝 (constantRayleigh (fun _ : BoxVertex r m => weight))) := by
    simpa only [constantRayleigh_eq] using hquotient
  rw [constantRayleigh_const] at hresult
  exact hresult

end HigherHierarchyBoxSpectral

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology

namespace HigherHierarchy.RectangularVertices

open MetricCodes.Spherical.HigherChannel

abbrev Vertex (r m : ℕ) := Fin (r + 1) → Fin (m + 1)

def signature {r : ℕ} (a : Fin (r + 1) → ℝ)
    (n : ℕ) {m : ℕ} (v : Vertex r m) : Fin (r + 1) → ℕ :=
  fun i => flooredCoordinates a n i + (v i).val

theorem tendsto_offset_div {r m : ℕ}
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => ((v n i).val : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (show (v n i).val ≤ m by omega)

theorem tendsto_signature_ratio {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (i : Fin (r + 1)) (ha : 0 ≤ a i) :
    Tendsto (fun n : ℕ => (signature a n (v n) i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  have hfloor := tendsto_flooredCoordinates_ratio a i ha
  have hoffset := tendsto_offset_div v i
  convert hfloor.add hoffset using 1
  · ext n
    simp [signature, Nat.cast_add, add_div]
  · simp

theorem eventually_signature_lt_of_lt {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (i j : Fin (r + 1)) (hi : 0 ≤ a i) (hj : 0 ≤ a j)
    (hij : a i < a j) :
    ∀ᶠ n : ℕ in atTop, signature a n (v n) i < signature a n (v n) j := by
  have hratio :=
    ((tendsto_signature_ratio a v j hj).sub
      (tendsto_signature_ratio a v i hi)).eventually
        (Ioi_mem_nhds (sub_pos.mpr hij))
  filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hcast :
      (signature a n (v n) i : ℝ) < signature a n (v n) j := by
    apply (div_lt_div_iff_of_pos_right hnreal).mp
    linarith
  exact_mod_cast hcast

theorem eventually_signature_strictAnti {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    ∀ᶠ n : ℕ in atTop, StrictAnti (signature a n (v n)) := by
  have hall :
      ∀ᶠ n : ℕ in atTop, ∀ i : Fin r,
        signature a n (v n) i.succ <
          signature a n (v n) i.castSucc := by
    apply eventually_all.2
    intro i
    exact eventually_signature_lt_of_lt a v i.succ i.castSucc
      (ha i.succ) (ha i.castSucc)
      (hanti (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  filter_upwards [hall] with n hn
  exact Fin.strictAnti_iff_succ_lt.mpr hn

theorem eventually_strictInterlaces_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      HigherRepresentationGraph.StrictInterlaces
        (signature a n v) (flooredCoordinates b n) := by
  apply eventually_all.2
  intro v
  apply eventually_all.2
  intro i
  let V : ℕ → Vertex r m := fun _ => v
  have hab :=
    ((tendsto_signature_ratio a V i.castSucc
      (h.ambient_nonneg i.castSucc)).sub
      (tendsto_flooredCoordinates_ratio b i
        (h.stabilizer_pos i).le)).eventually
          (Ioi_mem_nhds (sub_pos.mpr (h.2 i).1))
  have hba :=
    ((tendsto_flooredCoordinates_ratio b i
      (h.stabilizer_pos i).le).sub
      (tendsto_signature_ratio a V i.succ
        (h.ambient_nonneg i.succ))).eventually
          (Ioi_mem_nhds (sub_pos.mpr (h.2 i).2))
  filter_upwards [hab, hba, eventually_gt_atTop (0 : ℕ)] with n hn hn' hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  constructor
  · exact_mod_cast
      ((div_lt_div_iff_of_pos_right hnreal).mp
        (show (flooredCoordinates b n i : ℝ) / n <
          (signature a n v i.castSucc : ℝ) / n by
            change 0 < _ at hn
            dsimp [V] at hn
            linarith))
  · exact_mod_cast
      ((div_lt_div_iff_of_pos_right hnreal).mp
        (show (signature a n v i.succ : ℝ) / n <
          (flooredCoordinates b n i : ℝ) / n by
            change 0 < _ at hn'
            dsimp [V] at hn'
            linarith))

theorem eventually_finiteInterlacing_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n) := by
  filter_upwards [eventually_strictInterlaces_all (m := m) a b h,
    eventually_ge_atTop (2 * r + 4)] with n hn hstable
  intro v
  exact ⟨hstable, (hn v).interlaces⟩

def correctedSignature {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (n : ℕ) : Fin (r + 1) → ℕ :=
  if Antitone (signature a n (v n)) then
    signature a n (v n)
  else
    Weyl.flooredWeight a n

theorem correctedSignature_antitone {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (hanti : Antitone a)
    (v : ℕ → Vertex r m) (n : ℕ) :
    Antitone (correctedSignature a v n) := by
  classical
  unfold correctedSignature
  split_ifs with h
  · exact h
  · exact Weyl.flooredWeight_antitone hanti n

theorem eventually_correctedSignature_eq {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    ∀ᶠ n : ℕ in atTop,
      correctedSignature a v n = signature a n (v n) := by
  filter_upwards [eventually_signature_strictAnti a ha hanti v]
    with n hn
  simp [correctedSignature, hn.antitone]

theorem tendsto_correctedSignature_ratio {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => (correctedSignature a v n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  apply (tendsto_signature_ratio a v i (ha i)).congr'
  filter_upwards [eventually_correctedSignature_eq a ha hanti v]
    with n hn
  rw [hn]

theorem tendsto_correctedSignature_atTop {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => correctedSignature a v n i) atTop atTop := by
  have hfloor :
      Tendsto (fun n : ℕ => flooredCoordinates a n i) atTop atTop := by
    exact tendsto_nat_floor_mul_atTop (a i) (ha i)
  apply tendsto_atTop_mono' atTop _ hfloor
  filter_upwards [eventually_correctedSignature_eq a
    (fun j => (ha j).le) hanti v] with n hn
  rw [hn]
  exact Nat.le_add_right _ _

theorem tendsto_log_vertexDimension_div_log_two {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (Weyl.dimension n (signature a n (v n))) /
          (n : ℝ)) / Real.log 2)
      atTop
      (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  have hcorrected := Weyl.tendsto_log_dimension_div_log_two
    (correctedSignature a v) a ha hanti
    (correctedSignature_antitone a hanti.antitone v)
    (tendsto_correctedSignature_atTop a ha hanti v)
    (tendsto_correctedSignature_ratio a (fun i => (ha i).le) hanti v)
  apply hcorrected.congr'
  filter_upwards [eventually_correctedSignature_eq a
    (fun i => (ha i).le) hanti v] with n hn
  rw [hn]

def vertexDimension {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) : ℝ :=
  Weyl.dimension n (signature a n v)

def dimensionSum {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Vertex r m, vertexDimension a n v

theorem eventually_vertexDimension_pos_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      0 < vertexDimension a n v := by
  have hdominant :
      ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
        StrictAnti (signature a n v) := by
    apply eventually_all.2
    intro v
    exact eventually_signature_strictAnti a
      (fun i => (ha i).le) hanti (fun _ => v)
  filter_upwards [hdominant, eventually_ge_atTop (2 * r + 4)]
    with n hn hstable v
  exact Weyl.dimension_pos hstable (hn v).antitone

theorem tendsto_log_finset_sum
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ i n, 0 < f i n)
    (hlim : ∀ i, Tendsto (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 H)) :
    Tendsto (fun n : ℕ => Real.log (∑ i, f i n) / (n : ℝ))
      atTop (𝓝 H) := by
  classical
  let s : Finset ι := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let M : ℕ → ℝ := fun n =>
    s.sup' hs (fun i => Real.log (f i n) / (n : ℝ))
  have hM : Tendsto M atTop (𝓝 H) := by
    simpa [M, Finset.sup'_const] using
      (Filter.Tendsto.finset_sup'_nhds_apply
        hs (fun i (_ : i ∈ s) => hlim i))
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast hs.card_pos
  have herr : Tendsto
      (fun n : ℕ => Real.log (s.card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hupper : Tendsto
      (fun n : ℕ => M n + Real.log (s.card : ℝ) / (n : ℝ))
      atTop (𝓝 H) := by
    simpa using hM.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hM hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    apply Finset.sup'_le hs _
    intro i hi
    apply div_le_div_of_nonneg_right _ hnreal.le
    apply Real.log_le_log (hf i n)
    exact Finset.single_le_sum (fun j _ => (hf j n).le) hi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbound : ∀ i ∈ s, f i n ≤ Real.exp ((n : ℝ) * M n) := by
      intro i hi
      apply Real.le_exp_of_log_le
      have hsup : Real.log (f i n) / (n : ℝ) ≤ M n := by
        exact Finset.le_sup' (fun i => Real.log (f i n) / (n : ℝ)) hi
      simpa [mul_comm] using (div_le_iff₀ hnreal).mp hsup
    have hsum :
        (∑ i ∈ s, f i n) ≤
          (s.card : ℝ) * Real.exp ((n : ℝ) * M n) := by
      simpa [nsmul_eq_mul] using
        (s.sum_le_card_nsmul (fun i => f i n)
          (Real.exp ((n : ℝ) * M n)) hbound)
    have hsumpos : 0 < ∑ i ∈ s, f i n := by
      exact Finset.sum_pos (fun i _ => hf i n) hs
    have hlog := Real.log_le_log hsumpos hsum
    rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    change Real.log (∑ i ∈ s, f i n) / (n : ℝ) ≤ _
    apply (div_le_iff₀ hnreal).2
    calc
      Real.log (∑ i ∈ s, f i n) ≤
          Real.log (s.card : ℝ) + (n : ℝ) * M n := hlog
      _ = (M n + Real.log (s.card : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp
        ring

theorem tendsto_log_finset_sum_of_eventually_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < f i n)
    (hlim : ∀ i, Tendsto (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 H)) :
    Tendsto (fun n : ℕ => Real.log (∑ i, f i n) / (n : ℝ))
      atTop (𝓝 H) := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hf)
  let g : ι → ℕ → ℝ := fun i n => if N ≤ n then f i n else 1
  have hg : ∀ i n, 0 < g i n := by
    intro i n
    dsimp [g]
    split_ifs with hn
    · exact hN n hn i
    · norm_num
  have hgeq : ∀ i, (fun n => g i n) =ᶠ[atTop] (fun n => f i n) := by
    intro i
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [g, hn]
  have hglim : ∀ i, Tendsto
      (fun n : ℕ => Real.log (g i n) / (n : ℝ)) atTop (𝓝 H) := by
    intro i
    apply (hlim i).congr'
    filter_upwards [hgeq i] with n hn
    rw [hn]
  have hsum := tendsto_log_finset_sum g H hg hglim
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [g, hn]

theorem tendsto_log_finset_sum_div_log_two_of_eventually_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < f i n)
    (hlim : ∀ i, Tendsto
      (fun n : ℕ => (Real.log (f i n) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 H)) :
    Tendsto
      (fun n : ℕ => (Real.log (∑ i, f i n) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 H) := by
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlim' : ∀ i, Tendsto
      (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 (H * Real.log 2)) := by
    intro i
    have h := (hlim i).mul_const (Real.log 2)
    simpa [hlog] using h
  have hsum := tendsto_log_finset_sum_of_eventually_pos
    f (H * Real.log 2) hf hlim'
  have h := hsum.div_const (Real.log 2)
  simpa [hlog] using h

theorem tendsto_log_dimensionSum_div_log_two {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (dimensionSum (m := m) a n) / (n : ℝ)) / Real.log 2)
      atTop
      (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  apply tendsto_log_finset_sum_div_log_two_of_eventually_pos
    (fun v n => vertexDimension a n v)
    (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))
    (eventually_vertexDimension_pos_all a ha hanti)
  intro v
  exact tendsto_log_vertexDimension_div_log_two a ha hanti (fun _ => v)

def nextVertex {r m : ℕ} (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) : Vertex r m :=
  Function.update v i ⟨(v i).val + 1, by omega⟩

theorem signature_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) :
    signature a n (nextVertex v i h) =
      raiseWeight (signature a n v) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [signature, nextVertex, raiseWeight]
    omega
  · simp [signature, nextVertex, raiseWeight, hj]

theorem tendsto_ambientShift_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1))
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => ambientShift n (lam n) i / (n : ℝ))
      atTop (𝓝 (a i + (1 / 2 : ℝ))) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hrow :=
    tendsto_const_div_atTop_nhds_zero_nat ((i.val : ℝ) + 1)
  convert (hlim.add (hdimension.div_const (2 : ℝ))).sub hrow using 1
  · ext n
    simp only [ambientShift, div_eq_mul_inv]
    ring
  · ring_nf

theorem tendsto_stabilizerShift_of_ratio {r : ℕ}
    (mu : ℕ → Fin r → ℕ)
    (b : Fin r → ℝ) (i : Fin r)
    (hlim : Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i))) :
    Tendsto (fun n : ℕ => stabilizerShift n (mu n) i / (n : ℝ))
      atTop (𝓝 (b i + (1 / 2 : ℝ))) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hone := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hrow :=
    tendsto_const_div_atTop_nhds_zero_nat ((i.val : ℝ) + 1)
  convert
    (hlim.add ((hdimension.sub hone).div_const (2 : ℝ))).sub hrow
      using 1
  · ext n
    simp only [stabilizerShift, div_eq_mul_inv]
    ring
  · ring_nf

theorem tendsto_channelFactor_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) (j : Fin r) (c d : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (((ambientShift n (lam n) i + c) ^ 2 -
          stabilizerShift n (mu n) j ^ 2) /
          ((ambientShift n (lam n) i + d) ^ 2 -
            ambientShift n (lam n) (i.succAbove j) ^ 2)))
      atTop
      (𝓝 ((quadraticCoordinate (a i) - quadraticCoordinate (b j)) /
        (quadraticCoordinate (a i) -
          quadraticCoordinate (a (i.succAbove j))))) := by
  have hai := tendsto_ambientShift_of_ratio lam a i (hlam i)
  have haj := tendsto_ambientShift_of_ratio lam a
    (i.succAbove j) (hlam (i.succAbove j))
  have hbj := tendsto_stabilizerShift_of_ratio mu b j (hmu j)
  have hc := tendsto_const_div_atTop_nhds_zero_nat c
  have hd := tendsto_const_div_atTop_nhds_zero_nat d
  have hnum := (hai.add hc).pow 2 |>.sub (hbj.pow 2)
  have hden := (hai.add hd).pow 2 |>.sub (haj.pow 2)
  have hne :
      quadraticCoordinate (a i) -
        quadraticCoordinate (a (i.succAbove j)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    exact Fin.ne_succAbove i j (h.quadratic_injective heq)
  have hnum' : Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i / (n : ℝ) + c / (n : ℝ)) ^ 2 -
          (stabilizerShift n (mu n) j / (n : ℝ)) ^ 2)
      atTop
      (𝓝 (quadraticCoordinate (a i) - quadraticCoordinate (b j))) := by
    convert hnum using 1
    unfold quadraticCoordinate
    ring_nf
  have hden' : Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i / (n : ℝ) + d / (n : ℝ)) ^ 2 -
          (ambientShift n (lam n) (i.succAbove j) / (n : ℝ)) ^ 2)
      atTop
      (𝓝 (quadraticCoordinate (a i) -
        quadraticCoordinate (a (i.succAbove j)))) := by
    convert hden using 1
    unfold quadraticCoordinate
    ring_nf
  have hlimit : Tendsto
      (fun n : ℕ =>
        (((ambientShift n (lam n) i / (n : ℝ) + c / (n : ℝ)) ^ 2 -
          (stabilizerShift n (mu n) j / (n : ℝ)) ^ 2) /
          ((ambientShift n (lam n) i / (n : ℝ) + d / (n : ℝ)) ^ 2 -
            (ambientShift n (lam n) (i.succAbove j) / (n : ℝ)) ^ 2)))
      atTop
      (𝓝 ((quadraticCoordinate (a i) - quadraticCoordinate (b j)) /
        (quadraticCoordinate (a i) -
          quadraticCoordinate (a (i.succAbove j))))) := by
    exact hnum'.div hden' hne
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_plusLeadingFactor_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (ha : 0 ≤ a i)
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i + wallShift n r) /
          (2 * ambientShift n (lam n) i))
      atTop (𝓝 ((a i + 1) / (2 * a i + 1))) := by
  have hambient := tendsto_ambientShift_of_ratio lam a i hlim
  have hwall := tendsto_wallShift_div r
  have hden : 2 * (a i + (1 / 2 : ℝ)) ≠ 0 := by positivity
  have hlimit :=
    (hambient.add hwall).div (hambient.const_mul (2 : ℝ)) hden
  have hconverted :
      Tendsto
        (fun n : ℕ =>
          (ambientShift n (lam n) i / (n : ℝ) +
            wallShift n r / (n : ℝ)) /
            (2 * (ambientShift n (lam n) i / (n : ℝ))))
        atTop (𝓝 ((a i + 1) / (2 * a i + 1))) := by
    convert hlimit using 1
    · congr 1
      ring
  apply hconverted.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_raisedMinusLeadingFactor_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (ha : 0 ≤ a i)
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i + 1 - wallShift n r) /
          (2 * (ambientShift n (lam n) i + 1)))
      atTop (𝓝 (a i / (2 * a i + 1))) := by
  have hambient := tendsto_ambientShift_of_ratio lam a i hlim
  have hone := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hshift := hambient.add hone
  have hwall := tendsto_wallShift_div r
  have hden : 2 * (a i + (1 / 2 : ℝ) + 0) ≠ 0 := by positivity
  have hlimit :=
    (hshift.sub hwall).div (hshift.const_mul (2 : ℝ)) hden
  have hconverted :
      Tendsto
        (fun n : ℕ =>
          (ambientShift n (lam n) i / (n : ℝ) +
              (1 : ℝ) / (n : ℝ) - wallShift n r / (n : ℝ)) /
            (2 * (ambientShift n (lam n) i / (n : ℝ) +
              (1 : ℝ) / (n : ℝ))))
        atTop (𝓝 (a i / (2 * a i + 1))) := by
    convert hlimit using 1
    · congr 1
      ring
  apply hconverted.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_plusProbability_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => plusProbability n (lam n) (mu n) i)
      atTop
      (𝓝 (((a i + 1) / (2 * a i + 1)) * lagrangeWeight a b i)) := by
  have hlead := tendsto_plusLeadingFactor_of_ratio
    lam a i (h.ambient_nonneg i) (hlam i)
  have hproduct := tendsto_finsetProd Finset.univ
    (fun j _ => tendsto_channelFactor_of_ratios
      a b h lam mu hlam hmu i j (1 / 2 : ℝ) 0)
  have hlimit := hlead.mul hproduct
  convert hlimit using 1
  · ext n
    unfold plusProbability activeDenominator
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 2
    funext j
    ring
  · unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
    rw [Finset.prod_div_distrib]

theorem tendsto_minusProbability_raiseWeight_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => minusProbability n
        (raiseWeight (lam n) i) (mu n) i)
      atTop
      (𝓝 ((a i / (2 * a i + 1)) * lagrangeWeight a b i)) := by
  have hlead := tendsto_raisedMinusLeadingFactor_of_ratio
    lam a i (h.ambient_nonneg i) (hlam i)
  have hproduct := tendsto_finsetProd Finset.univ
    (fun j _ => tendsto_channelFactor_of_ratios
      a b h lam mu hlam hmu i j (1 / 2 : ℝ) 1)
  have hlimit := hlead.mul hproduct
  convert hlimit using 1
  · ext n
    unfold minusProbability activeDenominator
    simp_rw [ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other _ i _ (Fin.succAbove_ne i _)]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 2
    funext j
    congr 2
    ring
  · unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
    rw [Finset.prod_div_distrib]

theorem tendsto_actualEdgeWeight_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt
          (plusProbability n (lam n) (mu n) i *
            minusProbability n (raiseWeight (lam n) i) (mu n) i))
      atTop (𝓝 (lagrangeWeight a b i * spectralAtom (a i))) := by
  have hplus := tendsto_plusProbability_of_ratios a b h
    lam mu hlam hmu i
  have hminus := tendsto_minusProbability_raiseWeight_of_ratios
    a b h lam mu hlam hmu i
  have hlimit := (hplus.mul hminus).sqrt
  have ha := h.ambient_nonneg i
  have hw := h.lagrangeWeight_pos i
  have hden : 0 < 2 * a i + 1 := by linarith
  convert hlimit using 1
  have hrad :
      (((a i + 1) / (2 * a i + 1)) * lagrangeWeight a b i) *
          ((a i / (2 * a i + 1)) * lagrangeWeight a b i) =
        (a i * (1 + a i)) *
          (lagrangeWeight a b i / (2 * a i + 1)) ^ 2 := by
    field_simp [hden.ne']
    ring
  rw [hrad, Real.sqrt_mul (mul_nonneg ha (by positivity)),
    Real.sqrt_sq (div_nonneg hw.le hden.le)]
  unfold spectralAtom quadraticCoordinate
  ring_nf

def edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  Real.sqrt
    (plusProbability n (signature a n v) (flooredCoordinates b n) i *
      minusProbability n (raiseWeight (signature a n v) i)
        (flooredCoordinates b n) i)

theorem tendsto_edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (v : Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => edgeWeight a b n v i)
      atTop (𝓝 (lagrangeWeight a b i * spectralAtom (a i))) := by
  apply tendsto_actualEdgeWeight_of_ratios a b h
    (fun n => signature a n v) (flooredCoordinates b)
  · intro j
    exact tendsto_signature_ratio a (fun _ => v) j
      (h.ambient_nonneg j)
  · intro j
    exact tendsto_flooredCoordinates_ratio b j
      (h.stabilizer_pos j).le

theorem eventually_edgeWeight_pos_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (ha : ∀ i, 0 < a i) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vertex r m) (i : Fin (r + 1)),
      0 < edgeWeight a b n v i := by
  apply eventually_all.2
  intro v
  apply eventually_all.2
  intro i
  have hai : 0 < a i := ha i
  have hquad : 0 < quadraticCoordinate (a i) := by
    unfold quadraticCoordinate
    exact mul_pos hai (by linarith)
  have hatom : 0 < spectralAtom (a i) := by
    unfold spectralAtom
    exact div_pos (Real.sqrt_pos.mpr hquad) (by linarith)
  exact (tendsto_edgeWeight a b h v i).eventually
    (Ioi_mem_nhds (mul_pos (h.lagrangeWeight_pos i) hatom))

end HigherHierarchy.RectangularVertices

end

noncomputable section

set_option autoImplicit false

open Metric
open scoped BigOperators InnerProductSpace Matrix

namespace HigherHierarchyFinitePerron

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Space (I : Type*) [Fintype I] := EuclideanSpace ℝ I

def operator (A : Matrix I I ℝ) : Space I →ₗ[ℝ] Space I :=
  Matrix.toEuclideanLin A

def continuousOperator (A : Matrix I I ℝ) : Space I →L[ℝ] Space I :=
  LinearMap.toContinuousLinearMap (operator A)

def rayleigh (A : Matrix I I ℝ) (x : Space I) : ℝ :=
  (continuousOperator A).rayleighQuotient x

theorem rayleigh_bddAbove (A : Matrix I I ℝ) :
    BddAbove
      (Set.range (fun x : {x : Space I // x ≠ 0} => rayleigh A x)) := by
  refine ⟨‖continuousOperator A‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans
    ((continuousOperator A).rayleighQuotient_le_norm x)

def topEigenvalue (A : Matrix I I ℝ) : ℝ :=
  ⨆ x : {x : Space I // x ≠ 0}, rayleigh A x

theorem rayleigh_le_top (A : Matrix I I ℝ)
    (x : Space I) (hx : x ≠ 0) :
    rayleigh A x ≤ topEigenvalue A := by
  exact le_ciSup (rayleigh_bddAbove A) ⟨x, hx⟩

theorem operator_isSymmetric (A : Matrix I I ℝ)
    (hA : Aᵀ = A) : (operator A).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  apply Matrix.IsHermitian.ext
  intro i j
  have h := congrArg (fun B : Matrix I I ℝ => B i j) hA
  simpa using h

theorem exists_topEigenvector (A : Matrix I I ℝ)
    (hA : Aᵀ = A) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x := by
  have h := (operator_isSymmetric A hA).hasEigenvalue_iSup_of_finiteDimensional
  have hvalue :
      Module.End.HasEigenvalue (operator A) (topEigenvalue A) := by
    simpa [topEigenvalue, rayleigh, continuousOperator,
      ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply] using h
  obtain ⟨x, hx⟩ := hvalue.exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

def coordinateAbs (x : Space I) : Space I :=
  WithLp.toLp 2 fun i : I => |x i|

theorem coordinateAbs_norm (x : Space I) :
    ‖coordinateAbs x‖ = ‖x‖ := by
  have hsquare : ‖coordinateAbs x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [coordinateAbs]
  nlinarith [norm_nonneg (coordinateAbs x), norm_nonneg x]

theorem coordinateAbs_ne_zero {x : Space I} (hx : x ≠ 0) :
    coordinateAbs x ≠ 0 := by
  intro habs
  have hnorm := coordinateAbs_norm x
  rw [habs, norm_zero] at hnorm
  exact hx (norm_eq_zero.mp hnorm.symm)

theorem inner_le_inner_coordinateAbs (A : Matrix I I ℝ)
    (hA : ∀ i j : I, 0 ≤ A i j) (x : Space I) :
    @inner ℝ (Space I) _ (operator A x) x ≤
      @inner ℝ (Space I) _ (operator A (coordinateAbs x))
        (coordinateAbs x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ i : I, (∑ j : I, A i j * x j) * x i) ≤
      ∑ i : I, (∑ j : I, A i j * |x j|) * |x i|
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hproduct : x j * x i ≤ |x j| * |x i| := by
    calc
      x j * x i ≤ |x j * x i| := le_abs_self _
      _ = |x j| * |x i| := abs_mul _ _
  calc
    A i j * x j * x i = A i j * (x j * x i) := by ring
    _ ≤ A i j * (|x j| * |x i|) :=
      mul_le_mul_of_nonneg_left hproduct (hA i j)
    _ = A i j * |x j| * |x i| := by ring

theorem rayleigh_eq_of_eigenvector (A : Matrix I I ℝ)
    (x : Space I) (hx : x ≠ 0) (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x) :
    rayleigh A x = eigenvalue := by
  change @inner ℝ (Space I) _ (operator A x) x / ‖x‖ ^ 2 = eigenvalue
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm : ‖x‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  field_simp [hnorm]

theorem rayleigh_le_coordinateAbs (A : Matrix I I ℝ)
    (hA : ∀ i j : I, 0 ≤ A i j) (x : Space I) :
    rayleigh A x ≤ rayleigh A (coordinateAbs x) := by
  change
    @inner ℝ (Space I) _ (operator A x) x / ‖x‖ ^ 2 ≤
      @inner ℝ (Space I) _ (operator A (coordinateAbs x))
        (coordinateAbs x) / ‖coordinateAbs x‖ ^ 2
  rw [coordinateAbs_norm]
  gcongr
  exact inner_le_inner_coordinateAbs A hA x

theorem exists_nonnegative_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hnonneg : ∀ i j : I, 0 ≤ A i j) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 ≤ x i := by
  obtain ⟨x, hx, heig⟩ := exists_topEigenvector A hsymm
  let y : Space I := coordinateAbs x
  have hy : y ≠ 0 := coordinateAbs_ne_zero hx
  have hbelow := rayleigh_le_coordinateAbs A hnonneg x
  have habove := rayleigh_le_top A y hy
  have hxray := rayleigh_eq_of_eigenvector A x hx (topEigenvalue A) heig
  rw [hxray] at hbelow
  have hyray : rayleigh A y = topEigenvalue A :=
    le_antisymm habove hbelow
  have hself : IsSelfAdjoint (continuousOperator A) :=
    (operator_isSymmetric A hsymm).isSelfAdjoint
  have hmax :
      IsMaxOn (continuousOperator A).reApplyInnerSelf
        (sphere (0 : Space I) ‖y‖) y := by
    intro z hz
    have hnorm : ‖z‖ = ‖y‖ := by simpa using hz
    have hznonzero : z ≠ 0 := by
      intro hzzero
      rw [hzzero, norm_zero] at hnorm
      exact hy (norm_eq_zero.mp hnorm.symm)
    have hray := rayleigh_le_top A z hznonzero
    rw [← hyray] at hray
    change
      (continuousOperator A).reApplyInnerSelf z / ‖z‖ ^ 2 ≤
        (continuousOperator A).reApplyInnerSelf y / ‖y‖ ^ 2 at hray
    rw [hnorm] at hray
    exact (div_le_div_iff_of_pos_right
      (sq_pos_of_pos (norm_pos_iff.mpr hy))).mp hray
  have heigy := hself.hasEigenvector_of_isMaxOn hy hmax
  refine ⟨y, hy, ?_, fun i => abs_nonneg (x i)⟩
  have happly := heigy.apply_eq_smul
  simpa [topEigenvalue, rayleigh, continuousOperator] using happly

theorem eigenvector_zero_of_positive_edge (A : Matrix I I ℝ)
    (hnonneg : ∀ i j : I, 0 ≤ A i j)
    (x : Space I) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x)
    {i j : I} (hzero : x i = 0) (hedge : 0 < A i j) :
    x j = 0 := by
  have hrow := congrArg (fun z : Space I => z i) heig
  change (∑ k : I, A i k * x k) = eigenvalue * x i at hrow
  rw [hzero, mul_zero] at hrow
  have hsingle : A i j * x j ≤ ∑ k : I, A i k * x k := by
    exact Finset.single_le_sum
      (fun k _ => mul_nonneg (hnonneg i k) (hx k))
      (Finset.mem_univ j)
  rw [hrow] at hsingle
  have hterm : A i j * x j = 0 :=
    le_antisymm hsingle (mul_nonneg (hnonneg i j) (hx j))
  exact (mul_eq_zero.mp hterm).resolve_left hedge.ne'

theorem eigenvector_zero_of_positive_path (A : Matrix I I ℝ)
    (hnonneg : ∀ i j : I, 0 ≤ A i j)
    (x : Space I) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x)
    {i j : I} (p : @Quiver.Path I (Matrix.toQuiver A) i j)
    (hzero : x i = 0) : x j = 0 := by
  induction p with
  | nil => exact hzero
  | @cons j k p e ih =>
      exact eigenvector_zero_of_positive_edge A hnonneg x hx
        eigenvalue heig ih e.down

theorem eigenvector_pos_of_irreducible (A : Matrix I I ℝ)
    (hirreducible : A.IsIrreducible)
    (x : Space I) (hxzero : x ≠ 0) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x) :
    ∀ i : I, 0 < x i := by
  intro i
  by_contra hnot
  have hzero : x i = 0 :=
    le_antisymm (le_of_not_gt hnot) (hx i)
  apply hxzero
  apply PiLp.ext
  intro j
  obtain ⟨p, _⟩ := hirreducible.connected i j
  simpa using eigenvector_zero_of_positive_path A hirreducible.nonneg
    x hx eigenvalue heig p hzero

theorem exists_positive_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 < x i := by
  obtain ⟨x, hx, heig, hnonneg⟩ :=
    exists_nonnegative_topEigenvector A hsymm hirreducible.nonneg
  exact ⟨x, hx, heig,
    eigenvector_pos_of_irreducible A hirreducible x hx hnonneg
      (topEigenvalue A) heig⟩

theorem exists_positive_unit_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : Space I,
      ‖x‖ = 1 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 < x i := by
  obtain ⟨x, hx, heig, hpos⟩ :=
    exists_positive_topEigenvector A hsymm hirreducible
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
    exact inv_mul_cancel₀ hnorm.ne'
  · rw [map_smul, heig]
    exact smul_comm _ _ _
  · intro i
    change 0 < ‖x‖⁻¹ * x i
    exact mul_pos (inv_pos.mpr hnorm) (hpos i)

theorem unit_coordinate_sq_sum {x : Space I} (hx : ‖x‖ = 1) :
    (∑ i : I, x i ^ 2) = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hx]
  norm_num

theorem exists_positive_unit_topEigenpair (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : I → ℝ,
      (∀ i : I, 0 < x i) ∧
      (∑ i : I, x i ^ 2) = 1 ∧
      (∀ i : I, ∑ j : I, A i j * x j = topEigenvalue A * x i) := by
  obtain ⟨x, hunit, heig, hpos⟩ :=
    exists_positive_unit_topEigenvector A hsymm hirreducible
  refine ⟨fun i => x i, hpos, unit_coordinate_sq_sum hunit, ?_⟩
  intro i
  have h := congrArg (fun z : Space I => z i) heig
  exact h

end HigherHierarchyFinitePerron

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology

namespace HigherHierarchyTrueGridAdjacency

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral

abbrev Vertex (r m : ℕ) := BoxVertex r m

def signature {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) :
    Fin (r + 1) → ℕ :=
  fun i => flooredCoordinates a n i + (v i).val

theorem signature_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) :
    signature a n (nextVertex v i h) = raiseWeight (signature a n v) i := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [signature, nextVertex, raiseWeight]
    omega
  · simp [signature, nextVertex, raiseWeight, hji]

def edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  Real.sqrt
    (plusProbability n (signature a n v) (flooredCoordinates b n) i *
      minusProbability n (raiseWeight (signature a n v) i)
        (flooredCoordinates b n) i)

theorem edgeWeight_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) :
    0 ≤ edgeWeight a b n v i := Real.sqrt_nonneg _

def matrix {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    Matrix (Vertex r m) (Vertex r m) ℝ :=
  adjacencyMatrix (edgeWeight (m := m) a b n)

theorem matrix_symmetric {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    (matrix (m := m) a b n)ᵀ = matrix a b n :=
  adjacencyMatrix_transpose _

theorem matrix_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) : 0 ≤ matrix a b n v w := by
  change
    0 ≤ forwardMatrix (edgeWeight (m := m) a b n) v w +
      forwardMatrix (edgeWeight (m := m) a b n) w v
  apply add_nonneg
  · unfold forwardMatrix
    exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact edgeWeight_nonneg a b n v i | exact le_rfl
  · unfold forwardMatrix
    exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact edgeWeight_nonneg a b n w i | exact le_rfl

def grid (r m : ℕ) : SimpleGraph (Vertex r m) where
  Adj v w :=
    ∃ i : Fin (r + 1),
      (∃ h : (v i).val < m, w = nextVertex v i h) ∨
      (∃ h : (w i).val < m, v = nextVertex w i h)
  symm := ⟨by
    intro v w ⟨i, h⟩
    exact ⟨i, h.symm⟩⟩
  loopless := ⟨by
    intro v hv
    obtain ⟨i, h | h⟩ := hv
    · obtain ⟨_, hv⟩ := h
      have hval := congrArg (fun z : Vertex r m => (z i).val) hv
      simp [nextVertex] at hval
    · obtain ⟨_, hv⟩ := h
      have hval := congrArg (fun z : Vertex r m => (z i).val) hv
      simp [nextVertex] at hval⟩

theorem grid_adj_nextVertex {r m : ℕ}
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    (grid r m).Adj v (nextVertex v i h) :=
  ⟨i, Or.inl ⟨h, rfl⟩⟩

def height {r m : ℕ} (v : Vertex r m) : ℕ :=
  ∑ i : Fin (r + 1), (v i).val

theorem reachable_zero {r m : ℕ} (v : Vertex r m) :
    (grid r m).Reachable (fun _ => 0) v := by
  classical
  induction hN : height v using Nat.strong_induction_on generalizing v with
  | ind N ih =>
      by_cases hz : v = (fun _ => 0)
      · subst v
        exact SimpleGraph.Reachable.rfl
      · have hpositive : ∃ i : Fin (r + 1), 0 < (v i).val := by
          by_contra hnot
          apply hz
          funext i
          apply Fin.ext
          apply Nat.eq_zero_of_not_pos
          intro hi
          exact hnot ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hpositive
        let u : Vertex r m :=
          Function.update v i ⟨(v i).val - 1, by omega⟩
        have hu : height u < height v := by
          unfold height
          change
            (∑ j : Fin (r + 1),
              (Function.update v i
                (⟨(v i).val - 1, by omega⟩ : Fin (m + 1)) j).val) <
              ∑ j : Fin (r + 1), (v j).val
          have hpoint (j : Fin (r + 1)) :
              (Function.update v i
                (⟨(v i).val - 1, by omega⟩ : Fin (m + 1)) j).val =
                Function.update (fun k : Fin (r + 1) => (v k).val)
                  i ((v i).val - 1) j := by
            by_cases hji : j = i
            · subst j
              simp
            · simp [Function.update_of_ne hji]
          simp_rw [hpoint]
          rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
          have hold :=
            Finset.sum_erase_add (Finset.univ : Finset (Fin (r + 1)))
              (fun j => (v j).val) (Finset.mem_univ i)
          rw [Finset.sdiff_singleton_eq_erase]
          omega
        have hless : height u < N := hN ▸ hu
        have hreach := ih (height u) hless u rfl
        have hstep : (u i).val < m := by
          dsimp [u]
          simp
          omega
        have heq : nextVertex u i hstep = v := by
          funext j
          by_cases hji : j = i
          · subst j
            apply Fin.ext
            simp [nextVertex, u]
            omega
          · simp [nextVertex, u, hji]
        have hedge : (grid r m).Reachable u v := by
          rw [← heq]
          exact (grid_adj_nextVertex u i hstep).reachable
        exact hreach.trans hedge

theorem grid_connected (r m : ℕ) : (grid r m).Connected := by
  apply (grid r m).connected_iff_exists_forall_reachable.mpr
  exact ⟨(fun _ => 0), reachable_zero⟩

private theorem forwardMatrix_nextVertex_pos_metriccodes2_dbb1ceac {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (hpositive : ∀ v i, (v i).val < m → 0 < edge v i)
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    0 < forwardMatrix edge v (nextVertex v i h) := by
  unfold forwardMatrix
  apply (Finset.sum_pos_iff_of_nonneg ?_).2
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [h, hpositive v i h]
  · intro j _
    split_ifs with hj heq
    · exact (hpositive v j hj).le
    · exact le_rfl
    · exact le_rfl

private theorem adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (hpositive : ∀ v i, (v i).val < m → 0 < edge v i)
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    0 < adjacencyMatrix edge v (nextVertex v i h) := by
  have hf := forwardMatrix_nextVertex_pos_metriccodes2_dbb1ceac edge hpositive v i h
  have hr : 0 ≤ forwardMatrix edge (nextVertex v i h) v := by
    unfold forwardMatrix
    exact Finset.sum_nonneg fun j _ => by
      split_ifs with hj heq
      · exact (hpositive (nextVertex v i h) j hj).le
      · exact le_rfl
      · exact le_rfl
  exact lt_of_lt_of_le hf (le_add_of_nonneg_right hr)

theorem matrix_pos_of_grid_adj {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hpositive : ∀ (v : Vertex r m) (i : Fin (r + 1)),
      (v i).val < m → 0 < edgeWeight a b n v i)
    {v w : Vertex r m} (hadj : (grid r m).Adj v w) :
    0 < matrix a b n v w := by
  obtain ⟨i, h | h⟩ := hadj
  · obtain ⟨hi, rfl⟩ := h
    exact adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac _ hpositive v i hi
  · obtain ⟨hi, rfl⟩ := h
    have hsym := congrArg
      (fun A : Matrix (Vertex r m) (Vertex r m) ℝ =>
        A w (nextVertex w i hi))
      (matrix_symmetric (m := m) a b n)
    change matrix a b n (nextVertex w i hi) w =
      matrix a b n w (nextVertex w i hi) at hsym
    rw [hsym]
    exact adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac _ hpositive w i hi

private theorem matrix_irreducible_of_connected_metriccodes2_dbb1ceac
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected)
    (A : Matrix V V ℝ)
    (hnonneg : ∀ v w, 0 ≤ A v w)
    (hedge : ∀ {v w}, G.Adj v w → 0 < A v w)
    (hexists : ∃ v w, G.Adj v w) : Matrix.IsIrreducible A := by
  refine ⟨hnonneg, ?_⟩
  letI : Quiver V := Matrix.toQuiver A
  have hstrong : Quiver.IsStronglyConnected V := by
    intro v w
    obtain ⟨p⟩ := hconnected.preconnected v w
    induction p with
    | nil => exact ⟨Quiver.Path.nil⟩
    | @cons u v w huv p ih =>
        exact ⟨(Quiver.Hom.toPath (PLift.up (hedge huv))).comp ih.some⟩
  obtain ⟨v, w, hvw⟩ := hexists
  exact hstrong.isSStronglyConnected_of_hom (PLift.up (hedge hvw))

theorem matrix_irreducible {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hm : 0 < m)
    (hpositive : ∀ (v : Vertex r m) (i : Fin (r + 1)),
      (v i).val < m → 0 < edgeWeight a b n v i) :
    (matrix (m := m) a b n).IsIrreducible := by
  apply matrix_irreducible_of_connected_metriccodes2_dbb1ceac (grid r m)
    (grid_connected r m) (matrix a b n) (matrix_nonneg a b n)
    (matrix_pos_of_grid_adj a b n hpositive)
  let v : Vertex r m := fun _ => 0
  have hv : (v (0 : Fin (r + 1))).val < m := by
    simpa [v] using hm
  exact ⟨v, nextVertex v 0 hv, grid_adj_nextVertex v 0 hv⟩

theorem eventually_matrix_irreducible {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, (matrix (m := m) a b n).IsIrreducible := by
  filter_upwards
    [MetricCodes.Spherical.HigherHierarchy.RectangularVertices.eventually_edgeWeight_pos_all
      (m := m) a b h ha] with n hn
  apply matrix_irreducible a b n hm
  intro v i _
  exact hn v i

end HigherHierarchyTrueGridAdjacency

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HigherHierarchyBoxChannels

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral
open MetricCodes.Spherical.HigherHierarchyTrueGridAdjacency

def plusEdge {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  plusProbability n (signature a n v) (flooredCoordinates b n) i

def minusEdge {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  minusProbability n (raiseWeight (signature a n v) i)
    (flooredCoordinates b n) i

def probability {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) : ℝ :=
  forwardMatrix (plusEdge (m := m) a b n) v w +
    forwardMatrix (minusEdge (m := m) a b n) w v

def vertexWeylDimension {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) : ℝ :=
  Weyl.dimension n (signature a n v)

theorem nextVertex_direction_injective {r m : ℕ}
    (v : Vertex r m) (i j : Fin (r + 1))
    (hi : (v i).val < m) (hj : (v j).val < m)
    (heq : nextVertex v i hi = nextVertex v j hj) : i = j := by
  by_contra hne
  have hcoord := congrArg (fun z : Vertex r m => (z i).val) heq
  simp [nextVertex, Function.update_of_ne hne] at hcoord

theorem nextVertex_not_forward_back {r m : ℕ}
    (v : Vertex r m) (i j : Fin (r + 1))
    (hi : (v i).val < m)
    (hj : (nextVertex v i hi j).val < m) :
    v ≠ nextVertex (nextVertex v i hi) j hj := by
  intro heq
  have hcoord := congrArg (fun z : Vertex r m => (z j).val) heq
  by_cases hji : j = i
  · subst j
    simp [nextVertex] at hcoord
    omega
  · simp [nextVertex, Function.update_of_ne hji] at hcoord

theorem forwardMatrix_nextVertex {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    forwardMatrix edge v (nextVertex v i hi) = edge v i := by
  classical
  unfold forwardMatrix
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    by_cases hj : (v j).val < m
    · simp only [dif_pos hj]
      split_ifs with heq
      · exact (hji (nextVertex_direction_injective v j i hj hi
          heq.symm)).elim
      · rfl
    · simp [hj]
  · simp

theorem forwardMatrix_nextVertex_reverse {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    forwardMatrix edge (nextVertex v i hi) v = 0 := by
  classical
  unfold forwardMatrix
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj heq
  · exact (nextVertex_not_forward_back v i j hi hj heq).elim
  · rfl
  · rfl

theorem probability_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    probability a b n v (nextVertex v i hi) = plusEdge a b n v i := by
  unfold probability
  rw [forwardMatrix_nextVertex, forwardMatrix_nextVertex_reverse]
  simp

theorem probability_nextVertex_reverse {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    probability a b n (nextVertex v i hi) v = minusEdge a b n v i := by
  unfold probability
  rw [forwardMatrix_nextVertex_reverse, forwardMatrix_nextVertex]
  simp

theorem probability_eq_zero_of_not_adjacent {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m)
    (h : ¬ (grid r m).Adj v w) : probability a b n v w = 0 := by
  classical
  unfold probability forwardMatrix
  have hforward :
      (∑ i : Fin (r + 1),
        if hi : (v i).val < m then
          if w = nextVertex v i hi then plusEdge a b n v i else 0
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi heq
    · exact (h ⟨i, Or.inl ⟨hi, heq⟩⟩).elim
    · rfl
    · rfl
  have hreverse :
      (∑ i : Fin (r + 1),
        if hi : (w i).val < m then
          if v = nextVertex w i hi then minusEdge a b n w i else 0
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi heq
    · exact (h ⟨i, Or.inr ⟨hi, heq⟩⟩).elim
    · rfl
    · rfl
  rw [hforward, hreverse]
  norm_num

theorem probability_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hinterlacing : ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n))
    (v w : Vertex r m) : 0 ≤ probability a b n v w := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex]
      exact (hinterlacing v).plusProbability_nonneg i
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse]
      unfold minusEdge
      rw [← signature_nextVertex a n w i hi]
      exact (hinterlacing (nextVertex w i hi)).minusProbability_nonneg i
  · rw [probability_eq_zero_of_not_adjacent a b n v w hadj]

theorem weyl_detailed_balance {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hinterlacing : ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n))
    (v w : Vertex r m) :
    vertexWeylDimension a n v * probability a b n v w =
      vertexWeylDimension a n w * probability a b n w v := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex, probability_nextVertex_reverse]
      unfold vertexWeylDimension plusEdge minusEdge
      rw [signature_nextVertex]
      exact actual_weyl_detailed_balance i (hinterlacing v)
        (by simpa [signature_nextVertex] using
          hinterlacing (nextVertex v i hi))
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse, probability_nextVertex]
      unfold vertexWeylDimension plusEdge minusEdge
      rw [signature_nextVertex]
      exact (actual_weyl_detailed_balance i (hinterlacing w)
        (by simpa [signature_nextVertex] using
          hinterlacing (nextVertex w i hi))).symm
  · have hreverse : ¬ (grid r m).Adj w v := by
      intro h'
      exact hadj h'.symm
    rw [probability_eq_zero_of_not_adjacent a b n v w hadj,
      probability_eq_zero_of_not_adjacent a b n w v hreverse]
    simp

theorem symmetric_probability_eq_trueGrid {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) :
    Real.sqrt (probability a b n v w * probability a b n w v) =
      HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex, probability_nextVertex_reverse]
      unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
      simp only [Matrix.add_apply, Matrix.transpose_apply]
      rw [forwardMatrix_nextVertex, forwardMatrix_nextVertex_reverse]
      simp [HigherHierarchyTrueGridAdjacency.edgeWeight,
        plusEdge, minusEdge]
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse, probability_nextVertex]
      unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
      simp only [Matrix.add_apply, Matrix.transpose_apply]
      rw [forwardMatrix_nextVertex_reverse, forwardMatrix_nextVertex]
      simp [HigherHierarchyTrueGridAdjacency.edgeWeight,
        plusEdge, minusEdge, mul_comm]
  · have hreverse : ¬ (grid r m).Adj w v := by
      intro h'
      exact hadj h'.symm
    rw [probability_eq_zero_of_not_adjacent a b n v w hadj,
      probability_eq_zero_of_not_adjacent a b n w v hreverse]
    simp only [zero_mul, Real.sqrt_zero]
    unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
      forwardMatrix
    try simp only [Matrix.add_apply, Matrix.transpose_apply]
    have hforward :
        (∑ i : Fin (r + 1),
          if hi : (v i).val < m then
            if w = nextVertex v i hi then
              HigherHierarchyTrueGridAdjacency.edgeWeight a b n v i
            else 0
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi heq
      · exact (hadj ⟨i, Or.inl ⟨hi, heq⟩⟩).elim
      · rfl
      · rfl
    have hback :
        (∑ i : Fin (r + 1),
          if hi : (w i).val < m then
            if v = nextVertex w i hi then
              HigherHierarchyTrueGridAdjacency.edgeWeight a b n w i
            else 0
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi heq
      · exact (hadj ⟨i, Or.inr ⟨hi, heq⟩⟩).elim
      · rfl
      · rfl
    erw [Matrix.add_apply, Matrix.transpose_apply, hforward, hback]
    norm_num

end HigherHierarchyBoxChannels

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology

namespace HigherHierarchyBoxPerron

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral

def constantVector (r m : ℕ) :
    HigherHierarchyFinitePerron.Space (BoxVertex r m) :=
  WithLp.toLp 2 fun _ : BoxVertex r m => (1 : ℝ)

theorem constantVector_ne_zero (r m : ℕ) :
    constantVector r m ≠ 0 := by
  intro hzero
  have h := congrArg
    (fun x : HigherHierarchyFinitePerron.Space (BoxVertex r m) =>
    x (fun _ => 0)) hzero
  simpa [constantVector] using h

theorem constantVector_norm_sq (r m : ℕ) :
    ‖constantVector r m‖ ^ 2 =
      (Fintype.card (BoxVertex r m) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [constantVector]

theorem constantVector_rayleigh {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    HigherHierarchyFinitePerron.rayleigh
      (adjacencyMatrix edge) (constantVector r m) =
      constantRayleigh edge := by
  change
    @inner ℝ (HigherHierarchyFinitePerron.Space (BoxVertex r m)) _
      (HigherHierarchyFinitePerron.operator
        (adjacencyMatrix edge) (constantVector r m))
      (constantVector r m) /
        ‖constantVector r m‖ ^ 2 = constantRayleigh edge
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ v : BoxVertex r m,
      (∑ w : BoxVertex r m,
        adjacencyMatrix edge v w * (1 : ℝ)) * (1 : ℝ)) /
          ‖constantVector r m‖ ^ 2 = constantRayleigh edge
  simp only [mul_one]
  rw [constantVector_norm_sq]
  rfl

theorem constantRayleigh_le_top {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    constantRayleigh edge ≤
      HigherHierarchyFinitePerron.topEigenvalue (adjacencyMatrix edge) := by
  rw [← constantVector_rayleigh]
  exact HigherHierarchyFinitePerron.rayleigh_le_top (adjacencyMatrix edge)
    (constantVector r m) (constantVector_ne_zero r m)

theorem boxWidth_ratio_tendsto :
    Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1))
      atTop (nhds 1) := by
  have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds
  have hlimit := hone.sub hinv
  convert hlimit using 1
  · ext m
    dsimp [Function.comp_def]
    have hden' : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · norm_num

theorem exists_boxWidth_spectral_gap
    {s gamma : ℝ} (hspectral : s < 2 * gamma) :
    ∃ m : ℕ, 0 < m ∧
      s < (2 * (m : ℝ) / (m + 1 : ℝ)) * gamma := by
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) :=
    tendsto_const_nhds
  have hfactor := (htwo.mul boxWidth_ratio_tendsto).mul_const gamma
  have hlimit :
      Tendsto (fun m : ℕ =>
        (2 * (m : ℝ) / (m + 1 : ℝ)) * gamma)
        atTop (nhds (2 * gamma)) := by
    convert hfactor using 1
    · ext m
      ring
    · ring_nf
  obtain ⟨m, hm, hpos⟩ :=
    ((hlimit.eventually (Ioi_mem_nhds hspectral)).and
      (eventually_gt_atTop (0 : ℕ))).exists
  exact ⟨m, hpos, hm⟩

theorem eventually_topEigenvalue_gt_of_edge_limits {r m : ℕ}
    (edge : ℕ → BoxVertex r m → Fin (r + 1) → ℝ)
    (weight : Fin (r + 1) → ℝ)
    (hlimit : ∀ (v : BoxVertex r m) (i : Fin (r + 1)),
      Tendsto (fun n : ℕ => edge n v i) atTop (nhds (weight i)))
    {s : ℝ}
    (hspectral :
      s < (2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i) :
    ∀ᶠ n : ℕ in atTop,
      s < HigherHierarchyFinitePerron.topEigenvalue
        (adjacencyMatrix (edge n)) := by
  have h := (constantRayleigh_tendsto edge weight hlimit).eventually
    (Ioi_mem_nhds hspectral)
  filter_upwards [h] with n hn
  exact hn.trans_le (constantRayleigh_le_top (edge n))

theorem exists_boxWidth_eventually_actual_topEigenvalue_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {s : ℝ}
    (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ m : ℕ, 0 < m ∧
      ∀ᶠ n : ℕ in atTop,
        s < HigherHierarchyFinitePerron.topEigenvalue
          (adjacencyMatrix
            (HigherHierarchy.RectangularVertices.edgeWeight
              (m := m) a b n)) := by
  obtain ⟨m, hm, hmargin⟩ :=
    exists_boxWidth_spectral_gap hspectral
  refine ⟨m, hm, ?_⟩
  apply eventually_topEigenvalue_gt_of_edge_limits
    (HigherHierarchy.RectangularVertices.edgeWeight (m := m) a b)
    (fun i => lagrangeWeight a b i * spectralAtom (a i))
    (fun v i =>
      HigherHierarchy.RectangularVertices.tendsto_edgeWeight a b h v i)
  simpa [HigherHierarchy.Gamma] using hmargin

theorem trueGrid_matrix_eq_rectangular {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n =
      adjacencyMatrix
        (HigherHierarchy.RectangularVertices.edgeWeight
          (m := m) a b n) := by
  rfl

theorem exists_boxWidth_eventually_positive_eigenpair_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ m : ℕ, 0 < m ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (eigenvalue : ℝ) (x : BoxVertex r m → ℝ),
          s < eigenvalue ∧
          (∀ v : BoxVertex r m, 0 < x v) ∧
          (∑ v : BoxVertex r m, x v ^ 2) = 1 ∧
          (∀ v : BoxVertex r m,
            ∑ w : BoxVertex r m,
                HigherHierarchyTrueGridAdjacency.matrix
                  (m := m) a b n v w * x w =
              eigenvalue * x v) := by
  obtain ⟨m, hm, hspectral'⟩ :=
    exists_boxWidth_eventually_actual_topEigenvalue_gt h hspectral
  refine ⟨m, hm, ?_⟩
  have hirreducible :=
    HigherHierarchyTrueGridAdjacency.eventually_matrix_irreducible
      (m := m) a b h ha hm
  filter_upwards [hspectral', hirreducible] with n hgap hconnected
  let A : Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
    HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n
  obtain ⟨x, hpositive, hunit, heigen⟩ :=
    HigherHierarchyFinitePerron.exists_positive_unit_topEigenpair
      A (HigherHierarchyTrueGridAdjacency.matrix_symmetric a b n)
      hconnected
  refine ⟨HigherHierarchyFinitePerron.topEigenvalue A,
    x, ?_, hpositive, hunit, heigen⟩
  change
    s < HigherHierarchyFinitePerron.topEigenvalue
      (HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n)
  rw [trueGrid_matrix_eq_rectangular]
  exact hgap

theorem exists_boxWidth_positive_gap_eventually_positive_eigenpair {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ (m : ℕ) (gap : ℝ), 0 < m ∧ 0 < gap ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (eigenvalue : ℝ) (x : BoxVertex r m → ℝ),
          s + gap < eigenvalue ∧
          (∀ v : BoxVertex r m, 0 < x v) ∧
          (∑ v : BoxVertex r m, x v ^ 2) = 1 ∧
          (∀ v : BoxVertex r m,
            ∑ w : BoxVertex r m,
                HigherHierarchyTrueGridAdjacency.matrix
                  (m := m) a b n v w * x w =
              eigenvalue * x v) := by
  let gap : ℝ := (2 * HigherHierarchy.Gamma a b - s) / 2
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith
  have hthreshold : s + gap < 2 * HigherHierarchy.Gamma a b := by
    dsimp [gap]
    linarith
  obtain ⟨m, hm, heigen⟩ :=
    exists_boxWidth_eventually_positive_eigenpair_gt h ha hthreshold
  exact ⟨m, gap, hm, hgap, heigen⟩

end HigherHierarchyBoxPerron

end

namespace HigherHierarchy

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Spherical.HigherChannel

theorem interlacing_strictAnti_stabilizer {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : StrictAnti b := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      have hlow := (h.2 i.succ).1
      have hhigh := (h.2 i.castSucc).2
      have hindex : i.succ.castSucc = i.castSucc.succ := by
        apply Fin.ext
        simp
      rw [hindex] at hlow
      exact hlow.trans hhigh

theorem tendsto_flooredCoordinates_succ_ratio {I : Type*}
    (a : I → ℝ) (i : I) (ha : 0 ≤ a i) :
    Tendsto
      (fun n : ℕ =>
        (flooredCoordinates a (n + 1) i : ℝ) / (n : ℝ))
      atTop (nhds (a i)) := by
  have hweight := (tendsto_flooredCoordinates_ratio a i ha).comp
    (tendsto_add_atTop_nat 1)
  have hratio :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds (1 : ℝ)) := by
    have h := SpherePacking.tendsto_natCast_div_self.add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    convert h using 1
    · ext n
      push_cast
      ring
    · norm_num
  have hproduct := hweight.mul hratio
  have heq :
      (fun n : ℕ =>
        ((flooredCoordinates a (n + 1) i : ℝ) /
          ((n + 1 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (flooredCoordinates a (n + 1) i : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have hsucc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simpa [Function.comp_def] using hproduct.congr' heq

theorem tendsto_log_stabilizerDimension_floor_current_div_log_two
    {r : ℕ} (b : Fin (r + 1) → ℝ)
    (hb : ∀ i, 0 < b i) (hanti : StrictAnti b) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (Weyl.dimension (n - 1) (Weyl.flooredWeight b n)) /
          (n : ℝ)) / Real.log 2)
      atTop (nhds (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (b i))) := by
  let lam : ℕ → Fin (r + 1) → ℕ :=
    fun n => Weyl.flooredWeight b (n + 1)
  have hbase := Weyl.tendsto_log_dimension_div_log_two lam b hb hanti
    (fun n => Weyl.flooredWeight_antitone hanti.antitone (n + 1))
    (fun i => by
      simpa [lam, Weyl.flooredWeight, Function.comp_def,
        Nat.cast_add, Nat.cast_one] using
        (tendsto_nat_floor_mul_atTop (b i) (hb i)).comp
          (tendsto_add_atTop_nat 1))
    (fun i => by
      simpa [lam, Weyl.flooredWeight, flooredCoordinates] using
        tendsto_flooredCoordinates_succ_ratio b i (hb i).le)
  have hshift := hbase.comp (tendsto_sub_atTop_nat 1)
  have hratio := SpherePacking.tendsto_nat_sequence_sub_cast_div
    (fun n : ℕ => n) 1 1 tendsto_id
      SpherePacking.tendsto_natCast_div_self
  have hproduct := hshift.mul hratio
  have heq :
      (fun n : ℕ =>
        ((Real.log (Weyl.dimension (n - 1) (lam (n - 1))) /
            ((n - 1 : ℕ) : ℝ)) / Real.log 2) *
          (((n - 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (Real.log (Weyl.dimension (n - 1) (Weyl.flooredWeight b n)) /
          (n : ℝ)) / Real.log 2) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpred : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    have hlog : Real.log 2 ≠ 0 :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hindex : n - 1 + 1 = n := by omega
    simp only [lam, hindex]
    field_simp
  simpa using hproduct.congr' heq

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology
open MetricCodes.Spherical.HigherProjectionInstantiation

structure IndexedHierarchyGraph (n : ℕ) where
  vertexCount : ℕ
  ambientDimension : ℕ
  fibreDimension : ℕ
  channelDimension : ℕ
  graph : MetricCodes.HigherProjectionGraph.Data
    (Fin vertexCount) (SpherePoint n)
    ambientDimension fibreDimension channelDimension

theorem eventually_const_mul_lt_rpow_of_logRate
    {q : ℕ → ℝ} {L R K : ℝ}
    (hq : ∀ᶠ n : ℕ in atTop, 0 < q n)
    (hlim : Tendsto
      (fun n : ℕ => (Real.log (q n) / (n : ℝ)) / Real.log 2)
      atTop (nhds L))
    (hR : L < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * q n < (2 : ℝ) ^ (R * (n : ℝ)) := by
  have hconstant :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log K)).div_const
      (Real.log 2)
  have hsum :
      Tendsto
        (fun n : ℕ =>
          (Real.log K / (n : ℝ)) / Real.log 2 +
            (Real.log (q n) / (n : ℝ)) / Real.log 2)
        atTop (nhds L) := by
    simpa using hconstant.add hlim
  have heq :
      (fun n : ℕ =>
        (Real.log K / (n : ℝ)) / Real.log 2 +
          (Real.log (q n) / (n : ℝ)) / Real.log 2) =ᶠ[atTop]
        (fun n : ℕ =>
          (Real.log (K * q n) / (n : ℝ)) / Real.log 2) := by
    filter_upwards [hq] with n hn
    rw [Real.log_mul hK.ne' hn.ne']
    ring
  have hrate := (hsum.congr' heq).eventually (Iio_mem_nhds hR)
  filter_upwards [hrate, hq, eventually_gt_atTop (0 : ℕ)]
    with n hn hqn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpositive : 0 < K * q n := mul_pos hK hqn
  have hlog : Real.log (K * q n) < (R * Real.log 2) * (n : ℝ) :=
    (div_lt_iff₀ hnreal).mp ((div_lt_iff₀ hlogtwo).mp hn)
  calc
    K * q n = Real.exp (Real.log (K * q n)) :=
      (Real.exp_log hpositive).symm
    _ < Real.exp (Real.log 2 * (R * (n : ℝ))) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    _ = (2 : ℝ) ^ (R * (n : ℝ)) :=
      (Real.rpow_def_of_pos (by norm_num) _).symm

theorem eventually_const_mul_rectangularWeylQuotient_lt
    {r m : ℕ} {R K : ℝ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (h : Interlacing a b) (hlast : 0 < a (Fin.last (r + 1)))
    (hR : Phi a b < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      K *
          (RectangularVertices.dimensionSum (m := m) a n /
            Weyl.dimension (n - 1)
              (Weyl.flooredWeight b n)) <
        (2 : ℝ) ^ (R * (n : ℝ)) := by
  have ha : ∀ i, 0 < a i := fun i =>
    hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
  have hb : ∀ i, 0 < b i := h.stabilizer_pos
  have hanti : StrictAnti a := h.strictAnti_ambient
  have hbanti : StrictAnti b := interlacing_strictAnti_stabilizer h
  have hpositive :
      ∀ᶠ n : ℕ in atTop,
        0 <
          RectangularVertices.dimensionSum (m := m) a n /
            Weyl.dimension (n - 1)
              (Weyl.flooredWeight b n) := by
    filter_upwards [RectangularVertices.eventually_vertexDimension_pos_all
      (m := m) a ha hanti, eventually_ge_atTop (2 * r + 5)]
      with n hn hstable
    apply div_pos
    · unfold RectangularVertices.dimensionSum
      apply Finset.sum_pos
      · intro i _
        exact hn i
      · exact Finset.univ_nonempty
    · apply Weyl.dimension_pos (by omega)
      exact Weyl.flooredWeight_antitone hbanti.antitone n
  have hlimit :
      Tendsto
        (fun n : ℕ =>
          (Real.log
            (RectangularVertices.dimensionSum (m := m) a n /
              Weyl.dimension (n - 1)
                (Weyl.flooredWeight b n)) /
            (n : ℝ)) / Real.log 2)
        atTop (nhds (Phi a b)) := by
    have hambient := RectangularVertices.tendsto_log_dimensionSum_div_log_two
      (m := m) a ha hanti
    have hstabilizer :=
      tendsto_log_stabilizerDimension_floor_current_div_log_two b hb hbanti
    have hdifference := hambient.sub hstabilizer
    apply hdifference.congr'
    filter_upwards [RectangularVertices.eventually_vertexDimension_pos_all
      (m := m) a ha hanti, eventually_ge_atTop (2 * r + 5)]
      with n hn hstable
    have hambientpos : 0 < RectangularVertices.dimensionSum (m := m) a n := by
      unfold RectangularVertices.dimensionSum
      exact Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
    have hstabilizerpos :
        0 < Weyl.dimension (n - 1) (Weyl.flooredWeight b n) :=
      Weyl.dimension_pos (by omega)
        (Weyl.flooredWeight_antitone hbanti.antitone n)
    rw [Real.log_div hambientpos.ne' hstabilizerpos.ne']
    ring
  exact eventually_const_mul_lt_rpow_of_logRate hpositive hlimit hR hK

-- Retain the graph and its spectral gap before taking code cardinalities.
def FixedLevelHierarchyCodeBound : Prop := ∀ {r : ℕ} {s R : ℝ}, 0 < s → s < 1 →
      ∀ (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
        Interlacing a b → 0 < a (Fin.last (r + 1)) →
          s < 2 * Gamma a b → Phi a b < R →
            ∃ (m : ℕ) (gap : ℝ) (_ : 0 < gap)
              (stable : ℕ → Prop) (_ : DecidablePred stable)
              (_ : ∀ᶠ n : ℕ in atTop, stable n)
              (G : (n : ℕ) → stable n → IndexedHierarchyGraph n),
                (∀ (n : ℕ) (h : stable n), 0 < (G n h).vertexCount) ∧
                (∀ (n : ℕ) (h : stable n), 0 < (G n h).fibreDimension) ∧
                (∀ (n : ℕ) (h : stable n) (x y : SpherePoint n),
                  (G n h).graph.correlation x y =
                    ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ) ∧
                (∀ᶠ n : ℕ in atTop,
                  ∀ h : stable n,
                    s + gap < (G n h).graph.eigenvalue) ∧
                (∀ᶠ n : ℕ in atTop,
                  ∀ h : stable n,
                    (∑ i : Fin (G n h).vertexCount,
                        ((G n h).graph.dimension i : ℝ)) /
                      ((G n h).fibreDimension : ℝ) =
                      RectangularVertices.dimensionSum (m := m) a n /
                        Weyl.dimension (n - 1)
                          (Weyl.flooredWeight b n))

#print axioms eventually_const_mul_rectangularWeylQuotient_lt

end
end HigherHierarchy
end Spherical
end MetricCodes
