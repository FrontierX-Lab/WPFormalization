import Papers.WP.Proof.Local.JointPerimeter.Catalogue
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter
import Papers.WP.Proof.Local.ClusterBoundaries.BoundaryIndex

/-! A genuine joint tuple perimeter budget for the SAME constructed support.
The generic finite catalogue creator is reused from its unique whole source,
not assumed as a result field or replaced by a single-curve construction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v
namespace WP.V5.JointPerimeter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.TupleAnnular
open WP.V5.Local.ClusterBoundaries WP.V5.Stage1.FinitePrimitive
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

/-- The WHOLE formal perimeter, before ambient-side deduplication, obeys
2 Lambda0 for the actual connected nonannular cluster of B union B². -/
theorem tuple_support_perimeter_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (R : ℝ) (hR : 0≤R) (ha : ∀ i,displacement (a i)≤R)
    (s : SupportCluster B hc h (shortBasedWords a) D) :
    boundaryLength (clusterSupport B hc h (shortBasedWords a) D
      (originalSupportingPieces B hc l) s.val s.property).piece.boundary≤
      4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  have hp:=originalSupportingPieces_boundaryLength_le B hc l
    (clusterCurves B hc h (shortBasedWords a) D s.val)
    (clusterCurves_nonempty B hc h (shortBasedWords a) D s.val)
    (clusterCurves_preconnected B hc h (shortBasedWords a) D s.val) s.property
  have hb:=tuple_cluster_length_le B hc h a D R hR ha s.val
  exact hp.trans (by nlinarith)

/-- Every individual FORMAL side has the same uniform physical bound. Both
sides of a self-pair remain present in the perimeter above. -/
theorem tuple_support_side_length_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (R : ℝ) (hR : 0≤R) (ha : ∀ i,displacement (a i)≤R)
    (s : SupportCluster B hc h (shortBasedWords a) D)
    (i : Fin (clusterSupport B hc h (shortBasedWords a) D
      (originalSupportingPieces B hc l) s.val s.property).piece.model.boundaries) :
    (clusterSupport B hc h (shortBasedWords a) D
      (originalSupportingPieces B hc l) s.val s.property).piece.model.curves.length
        ((clusterSupport B hc h (shortBasedWords a) D
          (originalSupportingPieces B hc l) s.val s.property).piece.boundary.curve i)≤
      4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  let Q:=clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l) s.val s.property
  have hp:=tuple_support_perimeter_le B hc h l a D R hR ha s
  apply le_trans (b:=boundaryLength Q.piece.boundary) ?_ hp
  exact Finset.single_le_sum (fun k _hk=>(Q.piece.model.curves.representative
    (Q.piece.boundary.curve k)).period_pos.le) (Finset.mem_univ i)

/-- The actual AMBIENT primitive assigned to every source support slot has
that same physical length. No slot ordering or arbitrary cut completion is
identified by this theorem. -/
theorem tuple_ambient_slot_length_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (R : ℝ) (hR : 0≤R) (ha : ∀ i,displacement (a i)≤R)
    (t : SupportSlot B hc h (shortBasedWords a) D (originalSupportingPieces B hc l)) :
    B.curves.length (supportSlotCurve B hc h (shortBasedWords a) D
      (originalSupportingPieces B hc l) t)≤4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  change B.curves.length
    ((clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l)
      t.1.val t.1.property).piece.primitiveProjection
        ((clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l)
          t.1.val t.1.property).piece.boundary.curve t.2))≤_
  rw [(clusterSupport B hc h (shortBasedWords a) D (originalSupportingPieces B hc l)
    t.1.val t.1.property).piece.length_preserved]
  exact tuple_support_side_length_le B hc h l a D R hR ha t.1 t.2

end WP.V5.JointPerimeter
