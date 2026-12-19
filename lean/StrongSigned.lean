import StrongCompression
import StrongCounting

/-! Ordered pairs of differences as ordered quadruples of signed sites. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Code

variable {ι : Type} {m : ℕ}

abbrev Pairs (ι : Type) := Diff ι × Diff ι

def siteIndex (b : Pairs ι) : Fin 4 → ι :=
  ![(b.1 0).1,(b.1 0).2,(b.2 0).1,(b.2 0).2]

def signedSite (X : ι → Space m) (k : Fin 4) (i : ι) :=
  if k = 1 ∨ k = 3 then -X i else X i

def entries (X : ι → Space m) (b : Pairs ι) (k : Fin 4) :=
  signedSite X k (siteIndex b k)

theorem index_inj : Function.Injective (siteIndex (ι := ι)) := by
  intro b c hbc
  apply Prod.ext
  · funext i
    fin_cases i
    exact Prod.ext (congrFun hbc 0) (congrFun hbc 1)
  · funext i
    fin_cases i
    exact Prod.ext (congrFun hbc 2) (congrFun hbc 3)

theorem entry_dist (X : ι → Space m) (b c : Pairs ι) (k : Fin 4) :
    ‖entries X b k - entries X c k‖ = ‖X (siteIndex b k) - X (siteIndex c k)‖ := by
  unfold entries signedSite
  split
  · rw [neg_sub_neg,norm_sub_rev]
  · rfl

theorem entry_norm (X : ι → Space m) (b : Pairs ι) (k : Fin 4) :
    ‖entries X b k‖ = ‖X (siteIndex b k)‖ := by
  unfold entries signedSite
  split <;> simp

theorem entry_sums (X : ι → Space m) (b : Pairs ι) :
    entries X b 0 + entries X b 1 = difference X b.1 ∧
    entries X b 2 + entries X b 3 = difference X b.2 := by
  simp [entries,signedSite,siteIndex,difference,sub_eq_add_neg]

theorem entries_legal {X : ι → Space m}
    (hs : ∀ i j, i ≠ j → 1 ≤ ‖X i-X j‖^2) (s : Finset (Pairs ι)) :
    Legal (fun b : s => entries X b.val) := by
  constructor
  · intro b c h
    apply Subtype.ext
    apply index_inj
    funext k
    by_contra hn
    have hh := hs _ _ hn
    rw [← entry_dist,show entries X b.val = entries X c.val from h,sub_self,norm_zero] at hh
    norm_num at hh
  · intro b c k h
    rw [entry_dist]
    apply hs
    intro he
    exact h (congrArg (signedSite X k) he)

theorem entries_card [Fintype ι] (X : ι → Space m) (s : Finset (Pairs ι)) (k : Fin 4) :
    distinctSites (fun b : s => entries X b.val) k ≤ Fintype.card ι := by
  classical
  unfold distinctSites
  have hh : Finset.univ.image (fun b : s => entries X b.val k) ⊆
      Finset.univ.image (signedSite X k) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans (by simp))

end Quantitative.Code
#print axioms Quantitative.Code.entries_legal
#print axioms Quantitative.Code.entries_card
#print axioms Quantitative.Code.entry_sums
