import StrongJetPoint

noncomputable section
open Real Quantitative.Central Quantitative.Rectangle Quantitative.FourPoint
namespace Quantitative.Model
open Jet

variable {s a r x b q h T z : ℝ} {S A R X D Q H L : Jet}

theorem width_ok (ha : A.Tracks z a) (hr : R.Tracks z r) (hz : |z| ≤ 1) :
    (widthJ A R).Tracks z (widthAt a r) :=
  ((pi_ok z).mul ((j3 z).add hr) hz).div (((j16 z).mul ha hz).mul ((j1 z).add hr) hz) hz

theorem alpha_ok (ha : A.Tracks z a) (hr : R.Tracks z r) (hz : |z| ≤ 1) :
    (alphaJ A R).Tracks z (alphaAt a r) := by
  have he := ha.mul (((j2 z).mul hr hz).sub (j1 z)) hz
  exact (he.mul ((j1 z).add hr) hz).div (hr.mul ((j3 z).add hr) hz) hz

theorem q_ok (ha : A.Tracks z a) (hr : R.Tracks z r) (hz : |z| ≤ 1) :
    (qJ A R).Tracks z (GaussianCS.width a r) :=
  ((hr.sq hz).add (ha.sq hz)).div ((j2 z).mul ha hz) hz

theorem loss_ok (ha : A.Tracks z a) (hr : R.Tracks z r) (hz : |z| ≤ 1) :
    (lossJ A R).Tracks z (Code.incidenceLoss a r) := by
  have he := ((width_ok ha hr hz).mul ((j1 z).add ((j2 z).mul hr hz)) hz).div
    ((j1 z).add hr) hz
  exact (jr44 z).mul (((j8 z).neg.mul he hz).exponential hz) hz

theorem allowance_ok (hs : S.Tracks z s) (ha : A.Tracks z a) (hr : R.Tracks z r)
    (ht : L.Tracks z T) (hz : |z| ≤ 1) :
    (allowanceJ S A R L).Tracks z (allowance s a r T) :=
  (j4 z).mul ((((jr1 z).neg.mul ht hz).sub (ceiling_ok hs hz)).sub
    ((loss_ok ha hr hz).div (j2 z) hz)) hz

theorem product_ok (ha : A.Tracks z a) (hr : R.Tracks z r) (hx : X.Tracks z x)
    (hb : D.Tracks z b) (hq : Q.Tracks z q) (hh : H.Tracks z h) (hz : |z| ≤ 1) :
    (productJ A R X D Q H).Tracks z (product a r x b q h) := by
  have he := (((hx.sq hz).div (hb.fourth hz) hz).mul (hh.sq hz) hz).mul hq hz
  have hi := ((he.mul ((j8 z).mul ha hz) hz).mul hr hz)
  have hj := (j1 z).add hr
  have ht := (((j3 z).add hr).div (j4 z) hz).seventh hz
  rw [product,pow_succ (1+r) 2]
  exact (hi.div ((hj.sq hz).mul hj hz) hz).mul ht hz

theorem test_ok (hs : S.Tracks z s) (ha : A.Tracks z a) (hr : R.Tracks z r)
    (hb : D.Tracks z b) (hq : Q.Tracks z q) (hh : H.Tracks z h)
    (ht : L.Tracks z T) (hz : |z| ≤ 1) (he : testJ S A R D Q H L = true) :
    test s a r b q h T := by
  have hp := allowance_ok hs ha hr ht hz
  have hw := product_ok ha hr ((d_ok hs hz).div (hs.sq hz) hz) hb hq hh hz
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp he
  exact ⟨hp.nonneg hz hl,hw.le (((j1 z).add hp).add ((hp.sq hz).div (j2 z) hz)) hz hu⟩

end Quantitative.Model
#print axioms Quantitative.Model.loss_ok
#print axioms Quantitative.Model.test_ok
