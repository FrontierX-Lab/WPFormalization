import Papers.WP.Proof.Local.JointPerimeter.Perimeter
import Papers.WP.Proof.Local.FunnelConfinement.Frame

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
open WP.V5.Local.ClusterBoundaries WP.V5.Stage1.FinitePrimitive WP.V5.Local.FixedTuple
open WP.V5.Local.FunnelConfinement
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

/-- Same original support and deck tuple at an arbitrary actual H² basepoint.
The physical perimeter does not depend on the frame from which it is read. -/
theorem tuple_support_perimeter_at_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (z : ℍ) (R : ℝ) (hR : 0≤R) (ha : ∀ i,dist z (a i • z)≤R)
    (s : SupportCluster B hc h (shortBasedWords a) D) :
    boundaryLength (clusterSupport B hc h (shortBasedWords a) D
      (originalSupportingPieces B hc l) s.val s.property).piece.boundary≤
      4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  have hp:=originalSupportingPieces_boundaryLength_le B hc l
    (clusterCurves B hc h (shortBasedWords a) D s.val)
    (clusterCurves_nonempty B hc h (shortBasedWords a) D s.val)
    (clusterCurves_preconnected B hc h (shortBasedWords a) D s.val) s.property
  have hb:=tuple_cluster_length_at_le B hc h a D z R hR ha s.val
  exact hp.trans (by nlinarith)

/-- All original primitive atoms in the TRUE frame window yield the same
joint physical perimeter budget on their actual B union B² support. No
individual-curve support or arbitrary independently chosen native core occurs. -/
theorem actual_window_support_perimeter_le (R : ℝ) (hR : 0≤R) (j : ℕ)
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (x : PSL2)
    (hx : x∈windowFrames (sourceGroup B.surface h) R j a)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(a.val i : PSL2))))
    (s : SupportCluster B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D) :
    boundaryLength (clusterSupport B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D
      (originalSupportingPieces B hc l) s.val s.property).piece.boundary≤
      4*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  apply tuple_support_perimeter_at_le B hc h l _ D (x • UpperHalfPlane.I) R hR ?_ s
  intro i
  rw [displacement_frame_basepoint]
  exact hx i

end WP.V5.JointPerimeter
