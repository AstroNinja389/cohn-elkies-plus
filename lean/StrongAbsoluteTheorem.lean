import StrongOrbitCertificate
import OpenMetric20

/-! The quantitative sphere packing bound, with no remaining geometric
or analytic hypotheses. -/
noncomputable section
open Real Filter Topology
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTUnconditionalCharacteristicMinor

namespace Quantitative

theorem quantitative_windows : WindowEstimates :=
  Lambert.graph_windows fixedLevelHierarchyCodeBound

theorem quantitative_density :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  (window_certificate quantitative_windows).1

theorem quantitative_root :
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) :=
  (window_certificate quantitative_windows).2.1

end Quantitative
#print axioms Quantitative.quantitative_windows
#print axioms Quantitative.quantitative_density
#print axioms Quantitative.quantitative_root
