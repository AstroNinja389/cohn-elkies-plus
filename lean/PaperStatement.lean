import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.LiminfLimsup

/-! Equation (1) and its corollary from A four-point bound for high-dimensional sphere packing.
This file imports Mathlib only. -/
noncomputable section
open Real MeasureTheory Filter
open scoped RealInnerProductSpace SchwartzMap
namespace PaperStatement

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def fraction {d : ℕ} (C : Set (E d)) (r L : ℝ) : ℝ :=
  volume.real ({x : E d | ∀ i, |x i| ≤ L} ∩ ⋃ x ∈ C, Metric.ball x r) /
    (2 * L) ^ d

/-- All positive radii and all sets of centers. -/
def Δ (d : ℕ) : ℝ := sSup {u : ℝ | ∃ (r : ℝ) (C : Set (E d)),
    0 < r ∧ C.Pairwise (fun x y => 2 * r ≤ dist x y) ∧
    limsup (fraction C r) atTop = u}

def hat {d : ℕ} (f : 𝓢(E d, ℝ)) (ξ : E d) : ℂ :=
  ∫ x : E d, (f x : ℂ) * Complex.exp (((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I)

def ratios (d : ℕ) : Set ℝ := {q | ∃ f : 𝓢(E d, ℝ),
    0 < (hat f 0).re ∧
    (∀ ξ, ∃ t : ℝ, 0 ≤ t ∧ hat f ξ = (t : ℂ)) ∧
    (∀ x, 1 ≤ ‖x‖ → f x ≤ 0) ∧
    f 0 / (hat f 0).re = q}

def LP (d : ℕ) : ℝ :=
  π ^ ((d : ℝ) / 2) / Real.Gamma (1 + (d : ℝ) / 2) / 2 ^ d * sInf (ratios d)

/-- The exact rational value of 2.15 times 10 to the power −11. -/
def D : ℝ := 43 / 2000000000000
def K : ℝ := √(2 * exp 1 / π)

def EquationOne : Prop :=
  limsup (fun d : ℕ => (Δ d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D) ∧
  limsup (fun d : ℕ => Δ d ^ (1 / (d : ℝ))) atTop ≤ K / 2 * exp (-D)

def Corollary : Prop :=
  ∀ c : ℝ, 0 < c → c < D → ∃ d₀ : ℕ, ∀ d ≥ d₀, Δ d ≤ exp (-c * d) * LP d

end PaperStatement

#print axioms PaperStatement.EquationOne
#print axioms PaperStatement.Corollary
