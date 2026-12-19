import StrongLambertNodes

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

theorem root_exists {w x : ℕ → ℝ} {S : Finset ℕ} {j : ℕ} {a b : ℝ}
    (hj : j ∈ S) (hw : 0 < w j) (ha : 0 < a) (hab : a < b) (hx : x j = node a)
    (hgap : ∀ i ∈ S.erase j, ∀ z ∈ Set.Icc a b, node z ≠ x i)
    (hh : 0 ≤ ∑ i ∈ S, w i/(node b-x i)) :
    ∃ z ∈ Set.Ioc a b, ∑ i ∈ S, w i/(node z-x i) = 0 := by
  let f := fun z => ∑ i ∈ S.erase j, w i/(node z-x i)
  let g := fun z => w j + (node z-x j)*f z
  have hn : ContinuousOn node (Set.Icc a b) := by
    unfold node
    refine ContinuousOn.div (f := fun _ : ℝ => (1:ℝ)) (g := fun z : ℝ => (4:ℝ)*sinh z^2)
      continuousOn_const (continuousOn_const.mul (Real.continuous_sinh.continuousOn.pow 2)) ?_
    intro z hz
    have : 0 < z := ha.trans_le hz.1
    positivity
  have hc : ContinuousOn f (Set.Icc a b) := by
    refine continuousOn_finsetSum _ (fun i hi => ?_)
    exact continuousOn_const.div (hn.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (hgap i hi z hz))
  have hg : ContinuousOn g (Set.Icc a b) :=
    continuousOn_const.add ((hn.sub continuousOn_const).mul hc)
  have he (z : ℝ) (hz : a < z) :
      g z = (node z-x j)*(∑ i ∈ S, w i/(node z-x i)) := by
    have hu : node z-x j ≠ 0 := sub_ne_zero.mpr (hx.symm ▸ (node_anti ha hz).ne)
    rw [← add_sum_erase _ _ hj,mul_add,mul_div_cancel₀ _ hu]
  have hl : 0 < g a := by simpa only [g,hx,sub_self,zero_mul,add_zero] using hw
  have hr : g b ≤ 0 := by
    rw [he b hab]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by rw [hx]; exact (node_anti ha hab).le)) hh
  obtain ⟨z,hz,hg0⟩ := intermediate_value_Icc' hab.le hg (show (0:ℝ) ∈ Set.Icc (g b) (g a)
    from ⟨hr,hl.le⟩)
  have hlz : a < z := hz.1.lt_of_ne (by rintro rfl; exact hl.ne' hg0)
  rw [he z hlz] at hg0
  exact ⟨z,⟨hlz,hz.2⟩,(mul_eq_zero.mp hg0).resolve_left
    (sub_ne_zero.mpr (by rw [hx]; exact (node_anti ha hlz).ne))⟩

end Quantitative.Lambert
#print axioms Quantitative.Lambert.root_exists
