import StrongLambertLimits
import StrongLambertInterlace
import StrongLambertSpeed
import StrongLambertMatch

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

open Quantitative.Angle

def coord (x : ℝ) := x*(1+x)

structure Pattern (N : ℕ) (a b r : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ N, 0 < a i
  between : ∀ j < N, a (j+1) < b j ∧ b j < a j
  weights : ∀ i ≤ N, 0 < r i
  roots : ∀ j < N, ∑ i ∈ range (N+1), r i/(coord (b j)-coord (a i)) = 0

def correlation (N : ℕ) (a r : ℕ → ℝ) :=
  (∑ i ∈ range (N+1), r i*edge (a i)) / (∑ i ∈ range (N+1), r i)

def cost (N : ℕ) (a b : ℕ → ℝ) :=
  (∑ i ∈ range (N+1), KL (a i)) - ∑ j ∈ range N, KL (b j)

def FiniteRate : Prop := ∀ (N : ℕ) (a b r : ℕ → ℝ), Pattern N a b r →
  ∀ s : ℝ, 0 < s → s < correlation N a r → Code.KernelRate s (cost N a b)

theorem realize {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ a b r, Pattern N a b r ∧ correlation N a r = gain t N ∧ cost N a b ≤ expense t N := by
  obtain ⟨z,hz⟩ := choose_all ht N
  refine ⟨fun i => degree (odd t i),z,weight t N,
    ⟨fun i _ => degree_pos (odd_pos ht i),fun j hj => (hz j hj).1,
      fun i _ => weight_pos ht N i,?_⟩,?_,?_⟩
  · intro j hj
    simpa only [coord,node_degree (odd_pos ht _),pole] using (hz j hj).2.2
  · simp only [correlation,weight_sum,speed_degree (odd_pos ht _),gain]
  simp only [cost,entropy_degree (odd_pos ht _),expense]
  exact sub_le_sub_left (sum_le_sum fun j hj => (hz j (mem_range.mp hj)).2.1) _

theorem finite_choice {t s ε : ℝ} (ht : 0 < t) (hs : s < 1-B t/A t) (hε : 0 < ε) :
    ∃ N a b r, Pattern N a b r ∧ s < correlation N a r ∧ cost N a b ≤ F t+ε := by
  have he := (expense_limit ht).eventually (gt_mem_nhds (show F t < F t+ε by linarith))
  obtain ⟨N,hN,hc⟩ := (((gain_limit ht).eventually (lt_mem_nhds hs)).and he).exists
  obtain ⟨a,b,r,h,hr,hu⟩ := realize ht N
  exact ⟨N,a,b,r,h,by rw [hr]; exact hN,hu.trans (le_of_lt hc)⟩

theorem finite_grid (h : FiniteRate) : GridRate := by
  intro P hp s hs hcut
  have hh : 0 < P := by linarith
  have ht := step_pos hh
  have hb : 0 < B (step P) := by
    rw [B_eq hh]
    exact div_pos (mul_pos hh (denominator_bounds hp).1) (by positivity)
  have he : s < 1-B (step P)/A (step P) := by
    rw [cutoffAt,← radius_eq hh] at hcut
    rwa [show 1/(2*(A (step P)/(2*B (step P)))) = B (step P)/A (step P)
      by field_simp [A_pos ht]] at hcut
  rw [← entropy_eq hp]
  apply Code.KernelRate.close
  intro ε hε
  obtain ⟨N,a,b,r,hpatt,hcorr,hc⟩ := finite_choice ht he hε
  exact ⟨_,_,le_rfl,hc,h N a b r hpatt s hs hcorr⟩

theorem finite_bound (h : FiniteRate) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d := grid_bound (finite_grid h)

end Quantitative.Lambert
#print axioms Quantitative.Lambert.finite_choice
#print axioms Quantitative.Lambert.finite_bound
