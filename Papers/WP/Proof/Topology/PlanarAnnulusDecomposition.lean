import Papers.WP.Proof.Topology.PlanarRingCellIntersection

noncomputable section
open Metric Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarCrosscutClosedCells WP.Topology.PlanarRingCells

namespace WP.Topology.PlanarAnnulusDecomposition

/-- Construct the two Jordan closed pieces directly from the original
nested-disk input. Their union is the exact normalized annulus and their
intersection is exactly the two connectors. A compatible parameterized gluing
is still needed to construct `AnnulusBetween`. -/
theorem exists_annulus_decomposition {f g : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (hnest : Set.range D.map ⊆ interior (Set.range E.map)) :
    ∃ (F : Plane ≃ₜ Plane) (l r : ℝ) (A B : Set Plane),
      F '' PlanarDiskRegion.boundary D = modelCurve ∧
      F '' PlanarDiskRegion.diskImage D = Plane.closedSquare 0 1 ∧
      F '' PlanarDiskRegion.diskInterior D = Plane.openSquare 0 1 ∧
      l < -1 ∧ 1 < r ∧
      IsJordanCurve (outerArc A l r ∪ threeSides 1) ∧
      IsJordanCurve (outerArc B l r ∪ threeSides (-1)) ∧
      upperCell A l r ∪ lowerCell B l r =
        F '' PlanarDiskRegion.diskImage E \ Plane.openSquare 0 1 ∧
      upperCell A l r ∩ lowerCell B l r = leftConnector l ∪ rightConnector r := by
  obtain ⟨F,l,r,hbd,hsq,hop,_,hcontained,hl,hr,h⟩ :=
    PlanarNestedSquareCrosscut.exists_nested_square_crosscut D E hnest
  obtain ⟨A,B,hcut,hu,hd⟩ := exists_two_second_crosscuts hl hr h hcontained
  have houter : F '' PlanarDiskRegion.diskImage E =
      closedRegion (F '' PlanarDiskRegion.boundary E) := by
    rw [PlanarDiskRegion.diskImage_eq_boundary_union_inside, Set.image_union,
      PlanarSquareNormalization.image_inside]
  refine ⟨F,l,r,A,B,hbd,hsq,hop,hl,hr,
    hu.isJordanCurve_union (cutPair_diameter_outerArc hl hr h hcut).symm,
    hd.isJordanCurve_union (cutPair_diameter_outerArc hl hr h hcut.symm).symm,?_,
    PlanarRingCellIntersection.cells_inter_exact_connectors hl hr h hcut hu hd⟩
  rw [houter]
  exact cells_union_exact_annulus hl hr h hcut hu hd

end WP.Topology.PlanarAnnulusDecomposition
