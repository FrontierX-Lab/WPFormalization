import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords
import Papers.WP.Proof.Critical.TrueCutRecording.Finite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.PositiveStarCount
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ}
  (beta : Fin n≃ParabolicCuspClass l.group)

/-- The canonical original finite-catalogue enumeration is an actual Window.
Every edge, both germs and the actual marked component are left in place. -/
def starWindow (q : StarRecord B hc l beta) (W : ℝ)
    (hShort : q.catalogue⊆B.curves.short W) : Window B q.catalogue.card W := by
  have hi : Function.Injective (finiteCatalogCurve B q.catalogue):=by
    intro i j he
    exact q.catalogue.equivFin.symm.injective (Subtype.ext he)
  refine ⟨finiteCatalogCurve B q.catalogue,hi,?_,?_,?_⟩
  · intro i
    exact q.simple _ (q.catalogue.equivFin.symm i).property
  · intro i j hij
    exact q.disjoint _ (q.catalogue.equivFin.symm i).property _
      (q.catalogue.equivFin.symm j).property (fun he=>hij (hi he))
  · intro i
    exact (B.curves.mem_short W _).mp (hShort (q.catalogue.equivFin.symm i).property)

/-- Full actual descriptor identity. No graph edge permutation, weak
multicurve tag or chosen isomorphism is inserted. -/
theorem starWindow_descriptor (q : StarRecord B hc l beta) (W : ℝ)
    (hShort : q.catalogue⊆B.curves.short W) :
    descriptor B hc l beta (starWindow B hc l beta q W hShort)=
      recordDescriptor B hc l q.catalogue q.simple q.disjoint beta := rfl

theorem starWindow_catalogue (q : StarRecord B hc l beta) (W : ℝ)
    (hShort : q.catalogue⊆B.curves.short W) :
    Finset.univ.image (starWindow B hc l beta q W hShort).val=q.catalogue := by
  ext gamma
  constructor
  · intro hg
    obtain ⟨i,_hi,he⟩:=Finset.mem_image.mp hg
    exact he ▸ (q.catalogue.equivFin.symm i).property
  · intro hg
    refine Finset.mem_image.mpr ⟨q.catalogue.equivFin ⟨gamma,hg⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val (q.catalogue.equivFin.symm_apply_apply ⟨gamma,hg⟩)

end WP.V5.Local.PositiveStarCount
