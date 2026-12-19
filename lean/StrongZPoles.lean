import StrongPairedCot

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def pole (n : ℕ) : ℝ := 4*n+2
def term (w : ℂ) (n : ℕ) : ℂ :=
  let b := (pole n : ℂ)
  (4/π)*((1+2/b)/(b+w*I)-(1-2/b)/(b-w*I))

theorem pole_min (n : ℕ) : 2 ≤ pole n := by unfold pole; simp

theorem pole_ne {w : ℂ} (hw : w ∈ strip) (n : ℕ) :
    (pole n:ℂ)+w*I ≠ 0 ∧ (pole n:ℂ)-w*I ≠ 0 := by
  have ht := abs_lt.mp (show |w.im| < 2 from hw)
  constructor <;> intro he <;> apply_fun Complex.re at he <;>
    simp at he <;> linarith [pole_min n]

theorem term_eq {w : ℂ} (hw : w ∈ strip) (hn : w ≠ 0) (n : ℕ) :
    term w n = ((2/w-I)*I/π) * pair (halfShift w) n := by
  have h₁ : halfShift w+n = ((pole n:ℂ)+w*I)/4 := by unfold halfShift pole; push_cast; ring
  have h₂ : halfShift w-(n+1) = -(((pole n:ℂ)-w*I)/4) := by unfold halfShift pole; push_cast; ring
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hb : (pole n:ℂ) ≠ 0 := by exact_mod_cast (show 0 < pole n by linarith [pole_min n]).ne'
  obtain ⟨hl,hu⟩ := pole_ne hw n
  unfold term pair
  dsimp only
  rw [h₁,h₂]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem term_limit {w : ℂ} (hw : w ∈ strip) (hn : w ≠ 0) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, term w j) atTop (𝓝 (fullZ w)) := by
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have he : fullZ w = ((2/w-I)*I/π)*((π:ℂ)*Complex.cot (π*halfShift w)) := by
    rw [(upper_eq hw).1,Z_explicit hn,cot_shift,← mul_assoc,div_mul_cancel₀ _ hπ]
    linear_combination ((2/w-I)*Complex.tanh (k*w))*Complex.I_sq
  simp_rw [term_eq hw hn,← Finset.mul_sum]
  rw [he]
  exact (paired_limit (half_mem hw)).const_mul _

end Quantitative.Saddle
#print axioms Quantitative.Saddle.term_limit
