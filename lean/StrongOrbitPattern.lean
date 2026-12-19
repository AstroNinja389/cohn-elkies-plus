import StrongOrbitWeights
import StrongOrbitRate
import StrongLambertFinite

noncomputable section
open Real Finset MetricCodes MetricCodes.Spherical.HigherHierarchy Quantitative.Angle
namespace Quantitative.Lambert

variable {N : ℕ} {a b r : ℕ → ℝ}

theorem Pattern.inter (h : Pattern N a b r) :
    Interlacing (fun i : Fin (N+1) => a i) (fun j : Fin N => b j) :=
  ⟨(h.pos N le_rfl).le,fun i => ⟨(h.between i i.isLt).2,(h.between i i.isLt).1⟩⟩

theorem cost_eq (N : ℕ) (a b : ℕ → ℝ) :
    cost N a b = Phi (fun i : Fin (N+1) => a i) (fun j : Fin N => b j) * log 2 := by
  have he (x : ℝ) : sphericalEntropy x * log 2 = KL x := by
    have hh : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
    unfold sphericalEntropy KL Real.logb
    field_simp
  rw [cost,Phi,sub_mul,sum_mul,sum_mul,Finset.sum_range,Finset.sum_range]
  simp only [he]

theorem Pattern.corr (h : Pattern N a b r) :
    correlation N a r = 2 * Spherical.HigherHierarchy.Gamma (fun i : Fin (N+1) => a i) (fun j : Fin N => b j) := by
  let R := fun i : Fin (N+1) => r i
  have hs : 0 < ∑ i, R i := sum_pos (fun i _ => h.weights i (by omega)) univ_nonempty
  have hw := Orbit.weights h.inter R (fun j => by
    have he := h.roots j j.isLt
    rw [Finset.sum_range] at he
    exact he)
  rw [correlation,Finset.sum_range,Finset.sum_range,div_eq_iff hs.ne',Spherical.HigherHierarchy.Gamma,mul_sum _ _ (2:ℝ),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi := hw i
  unfold R at hi
  rw [hi]
  unfold R edge spectralAtom quadraticCoordinate
  ring

theorem Pattern.corr_lt (h : Pattern N a b r) : correlation N a r < 1 := by
  have hp (i : ℕ) (hi : i ∈ range (N+1)) : 0 < r i := h.weights _ (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [correlation,div_lt_iff₀ (sum_pos hp (by simp)),one_mul]
  refine sum_lt_sum_of_nonempty (by simp) fun i hi => ?_
  have ha := h.pos i (Nat.le_of_lt_succ (mem_range.mp hi))
  apply mul_lt_of_lt_one_right (hp i hi)
  rw [edge,div_lt_one (by positivity)]
  have he := sq_sqrt (show 0 ≤ a i*(1+a i) by positivity)
  nlinarith [sqrt_nonneg (a i*(1+a i))]

theorem Pattern.realization (h : Pattern (N+1) a b r) (g : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hc : s < correlation (N+1) a r) :
    Code.KernelRate s (cost (N+1) a b) := by
  rw [cost_eq]
  exact Orbit.graph_rate g _ _ h.inter (h.pos _ le_rfl) hs (hc.trans h.corr_lt)
    (hc.trans_eq h.corr)

end Quantitative.Lambert
#print axioms Quantitative.Lambert.Pattern.realization
