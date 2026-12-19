import StrongBoxSlope
import StrongBoxComparison

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Rectangle

def G (s y : ℝ) :=
  (H (point s y)).re+log (d s y)/2+log (C s+v y)

def Gslope (s y : ℝ) :=
  K*((u y*v y-y/2*C s*u y-s/2*S s*v y)/(S s^2+u y^2))

theorem denom_positive {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    0 < C s+v y :=
  add_pos_of_pos_of_nonneg ((S_pos hs).trans_le (C_ge _)) ((trig hy).1.trans (trig hy).2.1)

theorem G_deriv {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    HasDerivAt (G s) (Gslope s y) y := by
  have hd : HasDerivAt (d s) (2*y) y := by
    unfold d
    simpa using ((hasDerivAt_id' y).fun_pow 2).const_add (s^2)
  have hc := denom_positive hs hy
  have hh := ((depth_H hs hy).fun_add ((hd.log (d_pos hs y).ne').div_const 2)).fun_add
    (((dv y).const_add (C s)).log hc.ne')
  convert hh using 1 <;> try rfl
  unfold Gslope Hslope
  have hS := S_pos hs
  have he : -u y*K/(C s+v y) = -u y*K*(C s-v y)/(S s^2+u y^2) := by
    rw [div_eq_div_iff hc.ne' (by positivity),← trig_sq]
    ring
  rw [he]
  ring

theorem G_le {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    Gslope s y ≤ speed s y := by
  exact mul_le_mul_of_nonneg_left (compare_algebra (S_pos hs) (C_ge _) (trig hy).1
    (trig hy).2.1 hy.1 (affine_bound hs hy)) K_pos.le

theorem G_compare {s y : ℝ} (hs : s ∈ span) (hy : y ∈ depths) :
    G s y ≤ G s 0 + ceiling s y := by
  let f (x : ℝ) := G s x-ceiling s x
  have hh (x : ℝ) (hx : x ∈ Icc 0 y) :
      HasDerivAt f (Gslope s x-speed s x) x :=
    (G_deriv hs ⟨hx.1,hx.2.trans hy.2⟩).fun_sub (ceiling_deriv s x)
  rcases hy.1.eq_or_lt with he|hl
  · rw [← he]; simp [ceiling,u]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f (fun x => Gslope s x-speed s x) hl
    (fun x h => (hh x h).continuousAt.continuousWithinAt)
    (fun x h => hh x (Ioo_subset_Icc_self h))
  have hm := G_le hs (y := x) ⟨hx.1.le,hx.2.le.trans hy.2⟩
  have ht := (div_le_iff₀ (sub_pos.mpr hl)).mp
    (show (f y-f 0)/(y-0) ≤ 0 by rw [← he]; linarith)
  have h₀ : ceiling s 0 = 0 := by simp [ceiling,u]
  unfold f at ht
  linarith

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.G_deriv
#print axioms Quantitative.Rectangle.G_compare
