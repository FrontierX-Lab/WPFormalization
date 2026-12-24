import Papers.WP.Proof.Local.CarrierPartition.Event

/-! The normal qualitative support creator does not change actual physical
support images. This is proved from its two genuine minimality clauses, not
assumed as equality of carriers, boundaries or fibre values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
universe u v
namespace WP.V5.SupportCreator
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)

/-- Two normal minimal supports of the SAME actual finite catalogue have
exactly the same physical filled interior. No primitive class or source
surface is replaced by an arbitrary isomorphic model. -/
theorem supportingPieceData_image_eq (F : Finset B.curves.Primitive)
    (P Q : SupportingPieceData B F) :
    P.piece.point '' intrinsicInterior P.piece.model=
      Q.piece.point '' intrinsicInterior Q.piece.model :=
  Set.Subset.antisymm (P.minimal Q.piece Q.region Q.boundary Q.contains)
    (Q.minimal P.piece P.region P.boundary P.contains)

/-- SAME physical image gives exact whole area by the original normal
region volume-form identities. This is an equality transport, not an area
bound or an inference from perimeter. -/
theorem supportingPieceData_area_eq (F : Finset B.curves.Primitive)
    (P Q : SupportingPieceData B F) :
    P.piece.model.surface.area univ=Q.piece.model.surface.area univ :=
  P.region.area_image.symm.trans
    ((congrArg B.surface.area (supportingPieceData_image_eq B F P Q)).trans Q.region.area_image)

theorem filledInterior_creator_eq (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P Q : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D) :
    filledInterior B hc h W D P s=filledInterior B hc h W D Q s :=
  supportingPieceData_image_eq B _ (clusterSupport B hc h W D P s.val s.property)
    (clusterSupport B hc h W D Q s.val s.property)

theorem cluster_area_creator_eq (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P Q : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D) :
    (clusterSupport B hc h W D P s.val s.property).piece.model.surface.area univ=
      (clusterSupport B hc h W D Q s.val s.property).piece.model.surface.area univ :=
  supportingPieceData_area_eq B _ (clusterSupport B hc h W D P s.val s.property)
    (clusterSupport B hc h W D Q s.val s.property)

theorem filledImages_creator_eq (P Q : SupportingPieceClassics B hc)
    (F : Finset B.curves.Primitive) : filledImages B hc P F=filledImages B hc Q F := by
  ext Y
  constructor
  · rintro ⟨c,hn,hY⟩
    refine ⟨c,hn,hY.trans ?_⟩
    exact supportingPieceData_image_eq B _ (P.support _
      (WP.Critical.ShortConfiguration.clusterPrimitives_nonempty B _ c)
      (WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B _ c) hn)
      (Q.support _ (WP.Critical.ShortConfiguration.clusterPrimitives_nonempty B _ c)
        (WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B _ c) hn)
  · rintro ⟨c,hn,hY⟩
    refine ⟨c,hn,hY.trans ?_⟩
    exact supportingPieceData_image_eq B _ (Q.support _
      (WP.Critical.ShortConfiguration.clusterPrimitives_nonempty B _ c)
      (WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B _ c) hn)
      (P.support _ (WP.Critical.ShortConfiguration.clusterPrimitives_nonempty B _ c)
        (WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B _ c) hn)

theorem allFilledImages_creator_eq (P Q : SupportingPieceClassics B hc) :
    allFilledImages B hc P=allFilledImages B hc Q := by
  ext Y
  constructor <;> rintro ⟨F,hF⟩
  · exact ⟨F,by rwa [←filledImages_creator_eq B hc P Q F]⟩
  · exact ⟨F,by rwa [filledImages_creator_eq B hc P Q F]⟩

/-- The ORIGINAL physical tuple event is identical for any two normal
support creators, before any frame integration or reindexing. -/
theorem physicalWordSupport_creator_iff (h : DeckRegularity B.surface)
    (P Q : SupportingPieceClassics B hc) (Y : Set B.surface.Point) {j : ℕ}
    (a : Fin j→PSL2) : physicalWordSupport B hc h P Y a↔physicalWordSupport B hc h Q Y a := by
  constructor <;> rintro ⟨D,hD⟩
  · exact ⟨D,by rwa [←filledImages_creator_eq B hc P Q _]⟩
  · exact ⟨D,by rwa [filledImages_creator_eq B hc P Q _]⟩

end WP.V5.SupportCreator
