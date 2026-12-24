import Papers.WP.Proof.Local.DisjointCarriers.Budgets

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
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.PrimitiveTransport
open WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- A TRUE physical boundary slot of an original region becomes a real
half-side incidence of the SAME actual cut child. The full cut may also
contain all boundaries of the other carrier. -/
theorem actual_child_incident_at_original_boundary {r : ℕ}
    (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
    (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (Q : IntrinsicPiece B) (RQ : IntrinsicRegionData B Q)
    (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (hY : Q.point '' intrinsicInterior Q.model=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model)
    (j : Fin Q.model.boundaries) (e : Fin r)
    (he : Q.primitiveProjection (Q.boundary.curve j)=sourceCurve B hc l kappa e) :
    ∃b : Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c:=by
  let gamma:=sourceCurve B hc l kappa e
  let p:=B.surface.project ((B.curves.representative gamma).axis 0)
  have hp : p∈B.curves.trace gamma:=⟨_,⟨0,rfl⟩,rfl⟩
  have hpQ : p∈frontier (Q.point '' intrinsicInterior Q.model):=
    boundary_trace_subset_frontier B Q RQ j (he.symm ▸ hp)
  rw [hY,(pieceAt_region B hc l kappa hi hs hd beta c).frontier_image] at hpQ
  obtain ⟨k,hk⟩:=mem_iUnion.mp hpQ
  rw [boundary_eq B hc l kappa hi hs hd beta c k] at hk
  let d:=(halfSideEquiv B hc l kappa hi hs hd beta c k).val.1
  have hdEq : d=e:=by
    by_contra hne
    have hdis : Disjoint (B.curves.trace (sourceCurve B hc l kappa d))
        (B.curves.trace (sourceCurve B hc l kappa e)):=by
      apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l _ _).mp
      simpa only [sourceCurve,Equiv.apply_symm_apply] using hd d e hne
    exact disjoint_left.mp hdis hk hp
  refine ⟨(halfSideEquiv B hc l kappa hi hs hd beta c k).val.2,?_⟩
  simpa only [←hdEq] using (halfSideEquiv B hc l kappa hi hs hd beta c k).property

/-- The actual boundary slots of the cut component give both directions
of the edge incidence criterion on the same physical carrier. -/
theorem actual_child_boundary_iff_edge_incidence {r : ℕ}
    (kappa : Fin r → Classes.Primitive l.group) (hi : Function.Injective kappa)
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (Q : IntrinsicPiece B) (RQ : IntrinsicRegionData B Q) (BQ : IntrinsicBoundaryData B Q)
    (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (hY : Q.point '' intrinsicInterior Q.model = (pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model)
    (e : Fin r) :
    sourceCurve B hc l kappa e ∈ boundaryCatalogue B Q ↔
      ∃ b : Fin 2, (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b) = c := by
  constructor
  · intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    exact actual_child_incident_at_original_boundary B hc l beta kappa hi hs hd Q RQ c hY j e hj
  · rintro ⟨b,hb⟩
    let V := pieceAt B hc l kappa hi hs hd beta c
    have hCat : boundaryCatalogue B Q = boundaryCatalogue B V :=
      boundaryCatalogue_image_eq B hc l Q V RQ (pieceAt_region B hc l kappa hi hs hd beta c)
        BQ (pieceAt_boundaryData B hc l kappa hi hs hd beta c) hY
    rw [hCat]
    let side := halfSideEquiv B hc l kappa hi hs hd beta c
    let j := side.symm ⟨(e,b),hb⟩
    have hj : (side j).val.1 = e := congrArg (fun q => q.val.1) (side.apply_symm_apply ⟨(e,b),hb⟩)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,
      (boundary_eq B hc l kappa hi hs hd beta c j).trans (congrArg (sourceCurve B hc l kappa) hj)⟩

/-- Actual TWO-root star cover: every edge of the literal union boundary
cut meets at least one of the TWO DISTINCT actual carrier children.
Shared seams and original ordered root labels are retained. -/
theorem disjoint_carriers_actual_children_cover_all_edges
    (P Q : SupportingPieceClassics B hc) (Y : CarrierImage B hc P) (Z : CarrierImage B hc Q)
    (hYZ : Disjoint Y.val Z.val) :
    let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)
    let kappa:=nativeEdges B hc l F
    let hi:=nativeEdges_injective B hc l F
    let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
    let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
    let D:=cutData B hc l kappa hi hs hd beta
    ∃c d : Fin D.components,c≠d ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model ∧
      ∀e : Fin F.card,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d:=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪boundaryCatalogue B (normalizedPiece B hc l Q Z)
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
    disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
  obtain ⟨c,d,hcd,hY,hZ⟩:=disjoint_carriers_are_distinct_actual_children B hc l beta P Q Y Z hYZ
  refine ⟨c,d,hcd,hY,hZ,?_⟩
  intro e
  have hm : sourceCurve B hc l kappa e∈F:=(sourceCurve_range B hc l F _).mpr ⟨e,rfl⟩
  rcases Finset.mem_union.mp hm with hFY|hFZ
  · obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hFY
    obtain ⟨b,hb⟩:=actual_child_incident_at_original_boundary B hc l beta kappa hi hs hd
      (normalizedPiece B hc l P Y) (normalizedRegion B hc l P Y) c
      ((normalized_image B hc l P Y).trans hY) j e hj
    exact ⟨b,Or.inl hb⟩
  · obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hFZ
    obtain ⟨b,hb⟩:=actual_child_incident_at_original_boundary B hc l beta kappa hi hs hd
      (normalizedPiece B hc l Q Z) (normalizedRegion B hc l Q Z) d
      ((normalized_image B hc l Q Z).trans hZ) j e hj
    exact ⟨b,Or.inr hb⟩

end WP.V5.Stage1.DisjointCarriers
