import Papers.WP.Proof.Local.TwoCarrierTypedSupport.ByCut
import Papers.WP.Proof.Local.PhysicalPairCut.AllCatalogues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance typedMembershipDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedMembershipFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

variable (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(P Q:SupportingPieceClassics B hc)

/-- Original physical pair association with ONE true short catalogue,
now retaining the exact ordered type/degree of its actual component images. -/
def TypedCatalogueAssociation (F:ShortCatalogue B W)(YZ:CarrierImage B hc P×CarrierImage B hc Q):Prop:=
  TypedPhysicalPairInCut B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
    M k1 k2 typeGenus typeCusps P Q YZ

/-- Exact represented physical event, retaining its actual geometric
cut/type restriction openly rather than assuming a classification law. -/
def TypedRepresentedPhysicalPair (YZ:CarrierImage B hc P×CarrierImage B hc Q):Prop:=
  ∃F:ShortCatalogue B W,TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F YZ

/-- The old true source catalogue is already unique; retaining its
actual root types cannot introduce a second catalogue or a half-factor. -/
theorem typed_catalogue_association_unique (F E:ShortCatalogue B W)
    (YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (hF:TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F YZ)
    (hE:TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q E YZ):F=E:=by
  apply catalogue_association_unique B hc l beta M P Q F E YZ
  · exact typed_physical_pair_in_cut B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
      M k1 k2 typeGenus typeCusps P Q YZ hF
  · exact typed_physical_pair_in_cut B hc l beta (nativeEdges B hc l E.val) (nativeEdges_injective B hc l E.val)
      (nativeEdges_simple B hc l E.val E.property.2.1) (nativeEdges_disjoint B hc l E.val E.property.2.2)
      M k1 k2 typeGenus typeCusps P Q YZ hE

/-- Once-only full catalogue normalization for arbitrary NN weights,
even for zero or infinite values. No expected count or bound is assumed. -/
theorem typed_catalogue_indicator_tsum (YZ:CarrierImage B hc P×CarrierImage B hc Q)(value:ℝ≥0∞):
    (∑'F:ShortCatalogue B W,
      if TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F YZ then value else 0)=
    if TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q YZ then value else 0:=by
  by_cases hp:TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q YZ
  · obtain ⟨F,hF⟩:=hp
    rw [ite_eq_left ⟨F,hF⟩]
    calc
      _=(if TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F YZ then value else 0):=by
        apply tsum_eq_single F
        intro E hE
        exact ite_eq_right (fun he=>hE (typed_catalogue_association_unique B hc l beta M k1 k2 typeGenus typeCusps P Q E F YZ he hF))
      _=value:=ite_eq_left hF
  · have hno(F:ShortCatalogue B W):¬TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F YZ:=
      fun hF=>hp ⟨F,hF⟩
    simp only [ite_eq_right (hno _),tsum_zero,ite_eq_right hp]

end WP.V5.Stage1.PairTypedSupport
