import Papers.WP.Proof.Combinatorics.RootedTransfer.Allocations
import Papers.WP.Proof.Combinatorics.CarrierCut.Outside

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedTransfer
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {r q : ℕ}

/-- Every actual outside component has a positive degree, derived from
original connectedness and existence of a selected root. No degree premise
is inserted into the source coefficient comparison. -/
lemma outsideDegrees_positive (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (j : Fin (Finset.univ\U).card) :
    1≤outsideDegrees S U j := by
  have hj : (outsideEnum U j).val∈outsideVertices S.emptyCuspData U := (outsideEnum U j).property
  have ht := outside_slot_positive S.emptyCuspData U hU hS _ hj
  simpa only [outsideDegrees,CutSkeleton.degree,CutGraphData.degree,slotCount,Fintype.card_subtype]
    using Nat.succ_le_of_lt ht

lemma outsideLengths_box (S : CutSkeleton r q) (U : Finset (Fin q))
    (x : Fin r → ℝ) (L0 : ℝ) (hx : ∀ e, x e∈Set.Icc (0 : ℝ) L0) :
    ∀ j t, outsideLengths S U x j t∈Set.Icc (0 : ℝ) L0 := by
  intro j t
  exact hx _

end WP.V5.Stage1.RootedTransfer
