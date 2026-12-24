import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyDecoder
import Papers.WP.Proof.Local.TwoRootSplitFunctor.Colours

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- Genuine complete matching to the two-vertex b=0 decoder. Original
root genera are literal; every cusp label, physical edge order and flip is
data. No desired inverse, count, source integral or statistical result is a field. -/
def EmptyMatching:=
  Σcusps:Fin n→Fin 2,
  Σe:Fin r≃Fin (Fintype.card (EmptyPair p)),
    {I:D.Isomorphism (emptyNominalCut p hEmpty e (D.genus c) (D.genus d) cusps)//
      I.vertexEquiv c=(0:Fin 2)∧I.vertexEquiv d=(1:Fin 2)}

variable (M:EmptyMatching D c d p hEmpty)

def emptyPhysicalFirst:Fin k1≃CarrierSide D c:=
  (emptyFirstLab p hEmpty M.2.1 (D.genus c) (D.genus d) M.1).trans
    (rootSideEquiv M.2.2.val M.2.2.property.1).symm

def emptyPhysicalSecond:Fin k2≃CarrierSide D d:=
  (emptySecondLab p hEmpty M.2.1 (D.genus c) (D.genus d) M.1).trans
    (rootSideEquiv M.2.2.val M.2.2.property.2).symm

/-- Exact original FIRST physical root slots, before lengths or averaging. -/
theorem emptyPhysicalFirst_transport (i:Fin k1):
    rootSideEquiv M.2.2.val M.2.2.property.1 (emptyPhysicalFirst D c d p hEmpty M i)=
      emptyFirstLab p hEmpty M.2.1 (D.genus c) (D.genus d) M.1 i:=
  (rootSideEquiv M.2.2.val M.2.2.property.1).apply_symm_apply _

/-- Exact original SECOND physical root slots, with its independent order. -/
theorem emptyPhysicalSecond_transport (i:Fin k2):
    rootSideEquiv M.2.2.val M.2.2.property.2 (emptyPhysicalSecond D c d p hEmpty M i)=
      emptySecondLab p hEmpty M.2.1 (D.genus c) (D.genus d) M.1 i:=
  (rootSideEquiv M.2.2.val M.2.2.property.2).apply_symm_apply _

include M in
theorem empty_matching_roots_distinct:c≠d := by
  intro h
  rcases M with ⟨cs,e,I,h0,h1⟩
  exact (by decide:(0:Fin 2)≠1) (h0.symm.trans ((congrArg I.vertexEquiv h).trans h1))

include M in
/-- The genuine whole matching itself has exactly two original vertices. -/
theorem empty_matching_components:D.components=2 := by
  rcases M with ⟨cs,e,I,h0,h1⟩
  exact (show D.components=2 from by
    simpa only [Fintype.card_fin,emptyNominalCut,WP.Critical.CutSkeleton.cutData] using
      Fintype.card_congr I.vertexEquiv)

end WP.V5.Stage1.FullJointMatching
