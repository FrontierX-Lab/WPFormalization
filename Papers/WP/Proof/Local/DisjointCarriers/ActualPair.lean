import Papers.WP.Proof.Local.DisjointCarriers.Boundaries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (P Q : SupportingPieceClassics B hc)

private theorem carrier_frontier_catalogue (SP : SupportingPieceClassics B hc)
    (Y : CarrierImage B hc SP) :
    frontier Y.val=⋃j,B.curves.trace ((normalizedPiece B hc l SP Y).primitiveProjection
      ((normalizedPiece B hc l SP Y).boundary.curve j)):=by
  rw [←normalized_image B hc l SP Y]
  exact (normalizedRegion B hc l SP Y).frontier_image

include l in
private theorem carrier_open (SP : SupportingPieceClassics B hc) (Y : CarrierImage B hc SP) :
    IsOpen Y.val:=by
  rw [←normalized_image B hc l SP Y]
  exact (normalizedPiece B hc l SP Y).image_open

private theorem own_or_foreign_trace_avoids (SP1 SP2 : SupportingPieceClassics B hc)
    (Y : CarrierImage B hc SP1) (Z : CarrierImage B hc SP2) (hYZ : Disjoint Y.val Z.val)
    (gamma : B.curves.Primitive)
    (hg : gamma∈boundaryCatalogue B (normalizedPiece B hc l SP1 Y)∪
      boundaryCatalogue B (normalizedPiece B hc l SP2 Z)) :
    Disjoint Y.val (B.curves.trace gamma):=by
  rcases Finset.mem_union.mp hg with hY|hZ
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hY
    have hsub : B.curves.trace ((normalizedPiece B hc l SP1 Y).primitiveProjection
        ((normalizedPiece B hc l SP1 Y).boundary.curve j))⊆frontier Y.val:=by
      rw [carrier_frontier_catalogue B hc l SP1 Y]
      exact fun x hx=>mem_iUnion.mpr ⟨j,hx⟩
    have hd : Disjoint Y.val (frontier Y.val):=by
      simpa only [(carrier_open B hc l SP1 Y).interior_eq] using (disjoint_interior_frontier (s:=Y.val))
    exact hd.mono_right hsub
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hZ
    have hsub : B.curves.trace ((normalizedPiece B hc l SP2 Z).primitiveProjection
        ((normalizedPiece B hc l SP2 Z).boundary.curve j))⊆frontier Z.val:=by
      rw [carrier_frontier_catalogue B hc l SP2 Z]
      exact fun x hx=>mem_iUnion.mpr ⟨j,hx⟩
    exact (Disjoint.frontier_right (carrier_open B hc l SP1 Y) hYZ).mono_right hsub

/-- A boundary class absent from the second physical boundary catalogue
misses the entire closed second carrier. -/
theorem carrier_boundary_disjoint_closed_other
    (Y : CarrierImage B hc P) (Z : CarrierImage B hc Q) (hYZ : Disjoint Y.val Z.val)
    (γ : B.curves.Primitive)
    (hγ : γ ∈ boundaryCatalogue B (normalizedPiece B hc l P Y))
    (hnot : γ ∉ boundaryCatalogue B (normalizedPiece B hc l Q Z)) :
    Disjoint (B.curves.trace γ) (closure Z.val) := by
  have hDis := own_or_foreign_trace_avoids B hc l Q P Z Y hYZ.symm γ (Finset.mem_union_right _ hγ)
  apply Set.disjoint_left.mpr
  intro x hx hz
  by_cases hZ : x ∈ Z.val
  · exact Set.disjoint_left.mp hDis hZ hx
  have hf : x ∈ frontier Z.val := by
    rw [(carrier_open B hc l Q Z).frontier_eq]
    exact ⟨hz,hZ⟩
  rw [carrier_frontier_catalogue B hc l Q Z] at hf
  obtain ⟨j,hj⟩ := mem_iUnion.mp hf
  let δ := (normalizedPiece B hc l Q Z).primitiveProjection ((normalizedPiece B hc l Q Z).boundary.curve j)
  have hd : δ ∈ boundaryCatalogue B (normalizedPiece B hc l Q Z) :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
  have hne : γ ≠ δ := fun h => hnot (h.symm ▸ hd)
  exact Set.disjoint_left.mp (normalized_carrier_boundaries_cross_disjoint B hc l P Q Y Z hYZ γ δ hγ hd hne) hx hj

/-- TWO arbitrary original carriers with disjoint interiors are exactly TWO
DISTINCT actual child pieces of ONE genuine original boundary-union cut.
The actual boundary catalogues are deduplicated only at equal curve classes;
no seam exclusion, piece-identification field or chosen-child premise occurs. -/
theorem disjoint_carriers_are_distinct_actual_children
    (Y : CarrierImage B hc P) (Z : CarrierImage B hc Q) (hYZ : Disjoint Y.val Z.val) :
    let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)
    let kappa:=nativeEdges B hc l F
    let hi:=nativeEdges_injective B hc l F
    let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
    let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
    ∃c d : Fin (cutData B hc l kappa hi hs hd beta).components,c≠d ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model:=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪boundaryCatalogue B (normalizedPiece B hc l Q Z)
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
  have hSubY : Y.val⊆sourceComplement B hc l kappa:=by
    intro x hx e he
    have hm : sourceCurve B hc l kappa e∈F:=(sourceCurve_range B hc l F _).mpr ⟨e,rfl⟩
    exact disjoint_left.mp (own_or_foreign_trace_avoids B hc l P Q Y Z hYZ _ hm) hx he
  have hSubZ : Z.val⊆sourceComplement B hc l kappa:=by
    intro x hx e he
    have hm : sourceCurve B hc l kappa e∈boundaryCatalogue B (normalizedPiece B hc l Q Z)∪
        boundaryCatalogue B (normalizedPiece B hc l P Y):=by
      rw [Finset.union_comm]
      exact (sourceCurve_range B hc l F _).mpr ⟨e,rfl⟩
    exact disjoint_left.mp (own_or_foreign_trace_avoids B hc l Q P Z Y hYZ.symm _ hm) hx he
  have hFront (SP : SupportingPieceClassics B hc) (V : CarrierImage B hc SP)
      (hCat : boundaryCatalogue B (normalizedPiece B hc l SP V)⊆F) :
      frontier V.val⊆⋃e,B.curves.trace (sourceCurve B hc l kappa e):=by
    intro x hx
    rw [carrier_frontier_catalogue B hc l SP V] at hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    obtain ⟨e,he⟩:=(sourceCurve_range B hc l F _).mp
      (hCat (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    exact mem_iUnion.mpr ⟨e,he.symm ▸ hj⟩
  obtain ⟨c,hcY,_hUniqueY⟩:=exists_unique_piece_of_frontier B hc l kappa hi hs hd beta Y.val
    (carrier_open B hc l P Y)
    (by rw [←normalized_image B hc l P Y];exact (normalizedPiece B hc l P Y).image_connected)
    (by rw [←normalized_image B hc l P Y];exact normalized_nonempty B hc l P Y)
    hSubY (hFront P Y Finset.subset_union_left)
  obtain ⟨d,hdZ,_hUniqueZ⟩:=exists_unique_piece_of_frontier B hc l kappa hi hs hd beta Z.val
    (carrier_open B hc l Q Z)
    (by rw [←normalized_image B hc l Q Z];exact (normalizedPiece B hc l Q Z).image_connected)
    (by rw [←normalized_image B hc l Q Z];exact normalized_nonempty B hc l Q Z)
    hSubZ (hFront Q Z Finset.subset_union_right)
  refine ⟨c,d,?_,hcY,hdZ⟩
  intro he
  have hEq : Y.val=Z.val:=by
    subst d
    exact hcY.trans hdZ.symm
  have hne : Y.val.Nonempty:=by
    rw [←normalized_image B hc l P Y]
    exact normalized_nonempty B hc l P Y
  obtain ⟨x,hx⟩:=hne
  exact disjoint_left.mp hYZ hx (hEq ▸ hx)

end WP.V5.Stage1.DisjointCarriers
