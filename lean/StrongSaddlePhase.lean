import StrongSaddleTail
import StrongShapeWindows

noncomputable section
open Real MeasureTheory Filter Set Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

structure Bounds where
  a : ℝ
  b : ℝ
  C : ℝ
  R : ℝ
  hb : 0 < b
  hC : 0 ≤ C
  hR : 0 < R

structure Peak (p : Bounds) (f : ℝ → ℂ) (A : ℝ) : Prop where
  cont : Continuous f
  hi : ∀ s, (f s).re-A ≤ -p.b*s^2
  lo : ∀ s, |s| ≤ p.R → -p.a*s^2 ≤ (f s).re-A
  osc : ∀ s, |s| ≤ p.R → |(f s).im| ≤ p.C*|s|^3

theorem Bounds.lower (p : Bounds) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (f : ℝ → ℂ) (A : ℝ), Peak p f A →
      exp ((d/2:ℝ)*(A-ε)) ≤ (∫ s, wave d f s).re := by
  have he : 0 < p.b*p.R^2/4 := div_pos (mul_pos p.hb (pow_pos p.hR 2)) (by norm_num)
  filter_upwards [uniform_error (p.hb.trans_le (le_max_right p.a p.b)) p.hb p.hC hε he,
    tail_change p.hR p.hb,eventually_gt_atTop 0] with d hu ht hd
  intro f A hf
  have hl : Local f A p.a p.b p.C p.R :=
    ⟨hf.cont.continuousOn,hf.lo,fun s _ => hf.hi s,hf.osc⟩
  have hs := hl.shape p.hR.le p.hC
  refine hu _ _ _ hs (ht _ _ A (wave_integrable hd p.hb hs.cont hs.hi)
    (wave_integrable hd p.hb hf.cont hf.hi) (fun _ hx => extend_eq hx) ?_)
  exact fun s _ => ⟨hs.hi s,hf.hi s⟩

def phase (P : ℂ → ℂ) (T t s : ℝ) :=
  let w := Path.xy s t
  fullH w+P (dual w)-↑(2*T/π:ℝ)*fullZ w

def weightShift (T : ℝ) := 1+log (2*T/π)

theorem packet_eq (P : ℂ → ℂ) {d : ℕ} (hd : 0 < d) (r t : ℝ) :
    row (packet (P ∘ dual) d (r^2)) t = wave d (phase P (shape d r) t) := by
  have he : (d/2:ℝ)*(2*shape d r/π) = π*r^2 := by
    unfold shape
    field_simp
  ext s : 1
  unfold row packet wave phase
  dsimp only [Function.comp_apply]
  rw [mul_sub,← mul_assoc,← Complex.ofReal_mul,he,Complex.ofReal_mul,Complex.ofReal_pow]
  congr 1
  ring

theorem radial_eq {P : ℂ → ℂ} (hP : Potential P) {d : ℕ} (hd : 0 < d)
    (r : ℝ) {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 0) :
    radial (family P) d 1 (r^2) = (∫ s, wave d (phase P (shape d r) t) s).re := by
  rw [hP.radial_line hd (sq_nonneg r) ht,packet_eq P hd]

theorem weighted_eq {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (A : ℝ) :
    r^d * exp ((d/2:ℝ)*A) = floor d (weightShift (shape d r)+A) := by
  have he : r^d = exp ((d:ℝ)*log r) := by rw [Real.exp_natCast_mul,exp_log hr]
  have hi : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [he,floor,normalizer,← exp_add,← exp_add,weightShift,shape,
    log_div hi.ne' (by positivity),log_mul (by positivity) pi_pos.ne',
    log_div (by positivity) pi_pos.ne',log_mul (by positivity) (by positivity),
    log_div (by positivity) hi.ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  congr 1
  push_cast
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Bounds.lower
#print axioms Quantitative.Saddle.radial_eq
#print axioms Quantitative.Saddle.weighted_eq
