import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.BoundaryIdentification
import Papers.WP.Proof.Geometry.ActualSupportMinimality.Avoidance

/-! OWN equality of the true open images. This is a topological region
argument after every actual support frontier has been identified. It does
not infer a metric isometry or equality of groups from equality of genus. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

/-- A nonempty actual open piece contained in a genuine pants occupies its
whole open image. No boundary-slot count for Q, or surjectivity on its pi1,
is a premise. The same ambient projection is retained in the conclusion. -/
theorem contained_open_image_eq (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (P Q : IntrinsicPiece B)
    (DP : IntrinsicRegionData B P) (DQ : IntrinsicRegionData B Q)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries = 1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (hsub : Q.point '' intrinsicInterior Q.model ⊆ P.point '' intrinsicInterior P.model)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty) :
    Q.point '' intrinsicInterior Q.model = P.point '' intrinsicInterior P.model := by
  classical
  let j : Fin P.model.boundaries := ⟨0,by omega⟩
  have hfP := WP.Critical.PantsCluster.intrinsic_single_boundary_frontier P DP hb j
  apply hsub.antisymm
  apply WP.V5.Stage1.SupportMinimal.preconnected_subset_of_avoids_frontier
    _ _ P.image_connected Q.image_open
  · apply Set.disjoint_left.mpr
    intro p hpP hpQF
    obtain ⟨i,hpi⟩ := Set.mem_iUnion.mp (DQ.frontier_image ▸ hpQF)
    have he := contained_boundary_eq_waist B hc P Q DP DQ hp hb BC LS J PC PP hsub j i
    rw [he] at hpi
    have hpPF : p ∈ frontier (P.point '' intrinsicInterior P.model) := hfP.symm ▸ hpi
    exact hpPF.2 (P.image_open.interior_eq.symm ▸ hpP)
  · obtain ⟨p,hp⟩ := hne
    exact ⟨p,hsub hp,hp⟩

end WP.V5.Stage1.PantsSupport
