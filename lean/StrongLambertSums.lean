import StrongLambertParity

noncomputable section
open Real
namespace Quantitative.Lambert

def massAt (t : ℝ) := 2*(w t-2*w (2*t))
def lossAt (t : ℝ) := 2*(w t-4*w (2*t))

theorem sum_all {t : ℝ} (ht : 0 < t) (k : ℝ) :
    HasSum (fun i => 2*(w (mesh t i)-k*w (2*mesh t i))) (2*(v t-k*v (2*t))) := by
  have he := ((sum_w ht).sub ((sum_w (show 0 < 2*t by positivity)).mul_left k)).mul_left 2
  simpa only [show ∀ i, 2*mesh t i = mesh (2*t) i by intro i; unfold mesh; ring] using he

theorem sum_A {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => massAt (odd t i)) (A t) := by
  have h := mesh_odd (f := massAt) (sum_all ht 2)
    (sum_all (show 0 < 2*t by positivity) 2)
  rw [show 2*(2*t) = 4*t by ring] at h
  convert h using 1
  unfold A
  ring

theorem sum_B {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => lossAt (odd t i)) (B t) := by
  have h := mesh_odd (f := lossAt) (sum_all ht 4)
    (sum_all (show 0 < 2*t by positivity) 4)
  rw [show 2*(2*t) = 4*t by ring] at h
  convert h using 1
  unfold B
  ring

theorem sum_F {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => entropy (odd t i) - entropy (even t i)) (F t) := by
  have he := sum_entropy (show 0 < 2*t by positivity)
  have ho := mesh_odd (sum_entropy ht) he
  simp only [even_mesh]
  rw [show 2*(2*t) = 4*t by ring] at he ho
  convert ho.sub he using 1
  unfold F
  ring

end Quantitative.Lambert
#print axioms Quantitative.Lambert.sum_A
#print axioms Quantitative.Lambert.sum_B
#print axioms Quantitative.Lambert.sum_F
