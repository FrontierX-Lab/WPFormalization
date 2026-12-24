import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyMap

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
local notation "A"=>contractedCut D c d hcd
local notation "z"=>contractedRoot D c d hcd
local notation "J"=>combinedLab D c d hcd L Q
local notation "p"=>completePattern A z J
include hRoots

/-- All original germs belong to the auxiliary finite root precisely in
this true two-vertex branch; actual component genera are not contracted. -/
theorem empty_auxiliary_all_germs (q:Fin r×Fin 2):(A).edgeVertex q=z:=
  (contractVertex_eq_root_iff D c d hcd (D.edgeVertex q)).mpr (hRoots _)

def emptyActualEdgeLab:Fin r≃Fin (Fintype.card (EmptyPair p)):=
  completeEdgeLab A z J (empty_auxiliary_all_germs D c d hcd hRoots)

def emptyActualFlip:Fin r→Bool:=
  completePairFlip A z J (empty_auxiliary_all_germs D c d hcd hRoots)

variable (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅)

/-- Exact ORIGINAL oriented halfedges of the b=0 decoder, before any
measure or source functional. The recorded flip acts once. -/
theorem empty_original_germ_coordinate (e:Fin r)(b:Fin 2):
    (J (@emptyGermSlotEquiv r k1 k2 p hEmpty (emptyActualEdgeLab D c d hcd hRoots L Q) (e,b))).val=
      (e,if emptyActualFlip D c d hcd hRoots L Q e then b.rev else b):=by
  change (J (emptyGermSlotMap p (emptyActualEdgeLab D c d hcd hRoots L Q) (e,b))).val=_
  exact completePairMap_coordinates A z J (empty_auxiliary_all_germs D c d hcd hRoots) e b

/-- Root colour is recovered from the actual combined slot, including
shared seams; no independent two-pattern model replaces the incidence. -/
theorem empty_original_incidence (e:Fin r)(b:Fin 2):
    D.edgeVertex (e,if emptyActualFlip D c d hcd hRoots L Q e then b.rev else b)=
      if (@emptyGermSlotEquiv r k1 k2 p hEmpty (emptyActualEdgeLab D c d hcd hRoots L Q) (e,b)).val<k1
      then c else d := by
  let i:=@emptyGermSlotEquiv r k1 k2 p hEmpty (emptyActualEdgeLab D c d hcd hRoots L Q) (e,b)
  have hc:(D.edgeVertex (J i).val=c)↔i.val<k1:=combinedLab_root_colour D c d hcd L Q i
  have hg:=(empty_original_germ_coordinate D c d hcd hRoots L Q hEmpty e b)
  change (J i).val=_ at hg
  rw [←hg]
  change D.edgeVertex (J i).val=if i.val<k1 then c else d
  by_cases hi:i.val<k1
  · rw [ite_eq_left hi]
    exact hc.mpr hi
  · rw [ite_eq_right hi]
    exact (hRoots _).resolve_left (fun h=>hi (hc.mp h))

end WP.V5.Stage1.FullJointMatching
