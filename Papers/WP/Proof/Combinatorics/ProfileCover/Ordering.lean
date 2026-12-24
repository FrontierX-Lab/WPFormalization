import Papers.WP.Proof.Combinatorics.ProfilePower.Integral
import Papers.WP.Proof.Combinatorics.CutClassified.Degrees
import Papers.WP.Proof.Combinatorics.CutClassified.Vectors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfileCover
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.CarrierCut
variable {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (a : Fin q → ℕ)

def baseCut : MulticurveCutData 0 r := S.cutData a Fin.elim0

def oneCaps : Finset (Fin q) := CutClassified.degreeOneCaps (baseCut S a) U
def twoCaps : Finset (Fin q) := CutClassified.degreeTwoCaps (baseCut S a) U
def stableOutside : Finset (Fin q) := CutClassified.stableVertices (baseCut S a) U

/-- Complete ordering of the ORIGINAL exterior vertices according to their
actual source cap/stable type. The map is constructed, not a result field. -/
def actualOrder (hU : U.Nonempty) (hS : S.Connected) :
    Fin (Finset.univ\U).card ≃ Fin ((oneCaps S U a).card+(twoCaps S U a).card+(stableOutside S U a).card) :=
  (outsideEnum U).trans (CutClassified.sortedEnumeration (baseCut S a) U hU hS).symm

lemma actualOrder_vertex (hU : U.Nonempty) (hS : S.Connected)
    (i : Fin ((oneCaps S U a).card+(twoCaps S U a).card+(stableOutside S U a).card)) :
    (outsideEnum U ((actualOrder S U a hU hS).symm i)).val=
      (CutClassified.sortedEnumeration (baseCut S a) U hU hS i).val := by
  exact congrArg Subtype.val ((outsideEnum U).apply_symm_apply _)

lemma degree_eq_base_slots (i : Fin q) : S.degree i=slotCount (baseCut S a) i := by
  simp only [CutSkeleton.degree,CutGraphData.degree,slotCount,Fintype.card_subtype]
  rfl

lemma actualOrder_capDegrees (hU : U.Nonempty) (hS : S.Connected) :
    capDegreesOf S U (actualOrder S U a hU hS)=
      WP.V5.Stage1.ActualBoundaryGraph.capDegrees (oneCaps S U a).card (twoCaps S U a).card := by
  funext i
  change S.degree (outsideEnum U ((actualOrder S U a hU hS).symm (Fin.castAdd (stableOutside S U a).card i))).val=_
  have hv := actualOrder_vertex S U a hU hS (Fin.castAdd (stableOutside S U a).card i)
  have hp := CutClassified.sortedEnumeration_cap (baseCut S a) U hU hS i
  exact (congrArg S.degree hv).trans ((congrArg S.degree hp).trans
    ((degree_eq_base_slots S a _).trans (CutClassified.caps_degree (baseCut S a) U i)))

lemma actualOrder_sortedGenus (hU : U.Nonempty) (hS : S.Connected)
    (i : Fin ((oneCaps S U a).card+(twoCaps S U a).card+(stableOutside S U a).card)) :
    outsideGenus U a ((actualOrder S U a hU hS).symm i)=
      CutClassified.sortedGenus (baseCut S a) U hU hS i := by
  apply congrArg a
  exact actualOrder_vertex S U a hU hS i

lemma actualOrder_stableDegrees (hU : U.Nonempty) (hS : S.Connected)
    (i : Fin (stableOutside S U a).card) :
    stableDegreesOf S U (actualOrder S U a hU hS) i=CutClassified.stableDegrees (baseCut S a) U i := by
  change S.degree (outsideEnum U ((actualOrder S U a hU hS).symm
    (Fin.natAdd ((oneCaps S U a).card+(twoCaps S U a).card) i))).val=_
  have hv := actualOrder_vertex S U a hU hS
    (Fin.natAdd ((oneCaps S U a).card+(twoCaps S U a).card) i)
  have hp := CutClassified.sortedEnumeration_stable (baseCut S a) U hU hS i
  exact (congrArg S.degree hv).trans ((congrArg S.degree hp).trans (degree_eq_base_slots S a _))

end WP.V5.Stage1.ProfileCover
