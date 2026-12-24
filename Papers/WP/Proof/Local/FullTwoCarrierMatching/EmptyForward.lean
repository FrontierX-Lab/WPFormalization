import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyIncidence
import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyMatching

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hRoots:∀v:Fin D.components,v=c∨v=d)
 (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d)
local notation "p"=>completeJointPattern D c d hcd L Q
local notation "V"=>orderedTwoVertexEquiv D c d hcd hRoots
local notation "e"=>emptyActualEdgeLab D c d hcd hRoots L Q
variable (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅)

/-- The exact labelled cusp assignment of the original two vertices. -/
def emptyActualCusps:Fin n→Fin 2:=fun i=>V (D.cuspVertex i)

/-- Reconstruct the WHOLE original cut descriptor from its genuine b=0
pattern, original root genera, every cusp label and physical edge order. -/
def emptyDecoderToActual:
    (emptyNominalCut p hEmpty e (D.genus c) (D.genus d)
      (emptyActualCusps D c d hcd hRoots)).Isomorphism D where
  vertexEquiv:=(V).symm
  flip:=emptyActualFlip D c d hcd hRoots L Q
  genus_eq v:=by
    fin_cases v
    · change D.genus ((V).symm 0)=(if (0:Fin 2)=0 then D.genus c else D.genus d)
      rw [ite_eq_left rfl,←orderedTwoVertex_first D c d hcd hRoots,Equiv.symm_apply_apply]
    · change D.genus ((V).symm 1)=(if (1:Fin 2)=0 then D.genus c else D.genus d)
      rw [ite_eq_right (by decide:(1:Fin 2)≠0),←orderedTwoVertex_second D c d hcd hRoots,Equiv.symm_apply_apply]
  cusp_eq i:=Equiv.symm_apply_apply V (D.cuspVertex i)
  edge_eq e0 b:=by
    change (V).symm (if (@emptyGermSlotEquiv r k1 k2 p hEmpty e (e0,b)).val<k1 then (0:Fin 2) else 1)=_
    have h0:(V).symm 0=c:=(V).symm_apply_eq.mpr (orderedTwoVertex_first D c d hcd hRoots).symm
    have h1:(V).symm 1=d:=(V).symm_apply_eq.mpr (orderedTwoVertex_second D c d hcd hRoots).symm
    have hi:=empty_original_incidence D c d hcd hRoots L Q hEmpty e0 b
    by_cases ht:(@emptyGermSlotEquiv r k1 k2 p hEmpty e (e0,b)).val<k1
    · exact ((congrArg (V).symm (ite_eq_left ht)).trans h0).trans
        (hi.trans (ite_eq_left ht)).symm
    · exact ((congrArg (V).symm (ite_eq_right ht)).trans h1).trans
        (hi.trans (ite_eq_right ht)).symm

/-- A complete matching, not an assumed reconstruction or a cardinality
bound. The original ordered roots are sent to 0 and 1 respectively. -/
def emptyForward:EmptyMatching D c d p hEmpty :=
  ⟨emptyActualCusps D c d hcd hRoots,e,(emptyDecoderToActual D c d hcd hRoots L Q hEmpty).symm,
    orderedTwoVertex_first D c d hcd hRoots,orderedTwoVertex_second D c d hcd hRoots⟩

end WP.V5.Stage1.FullJointMatching
