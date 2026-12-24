import Papers.WP.Proof.Geometry.ActualCarrierNative.CarrierQuotient
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularBoundaryCircles
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularExteriorTruncation

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.StrongFGCore.Classical
open Set WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

/-- Ordinary finite-type convex-core geometry, expressed on the actual
coherent quotient and the existing closed hull of genuine axes.

Independent source: Borthwick--Judge--Perry, CMH 80 (2005), 483--515:
p485 finite generation implies geometric finiteness; pp485--487 cusp/funnel
decomposition; p504 the core is the hull of closed geodesics or equivalently
the surface with funnels removed; p506 its double has finite area.

The compact regular quotient carrier has finitely many exterior
components. A simple cuff selects a compact disk or a cyclic exterior
lift. The actual parabolic cutoff is compact by assembling these pieces.
This gives finite original core area and compact projected physical
frontier on the same quotient. -/
theorem finitelyGenerated_core_geometry (Γ : Subgroup PSL2)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    (interior (CoreCover.coreDomain Γ)).Nonempty ∧
      ConvexDomain.LocallyGeodesicBoundary (CoreCover.coreDomain Γ) ∧
        letI := CoherentLift.lift_discrete Γ l
        letI := CoherentLift.lift_free Γ l
        OrbitSurface.area l.group (ConvexDomain.imageDomain l.group (CoreCover.coreDomain Γ)) ≠ ⊤ ∧
          IsCompact (OrbitSurface.projection l.group '' frontier (CoreCover.coreDomain Γ)) := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  have hInt := FGCore.coreDomain_interior_nonempty_of_noncyclic Γ l hnc
  have hGeo := CoreCover.coreDomain_locallyGeodesicBoundary_of_nonempty_interior Γ hInt
  obtain ⟨z,r,_,hK,_,hReg,hPath,_,hCharts⟩ :=
    FGCore.original_compact_regular_subsurface Γ l hfg hnc
  let K := Metric.closedBall (OrbitSurface.projection l.group z) r
  have hCuffs := FGCore.actual_compact_regular_frontier_has_simple_cuffs K hK hCharts
  have hTrim := FGCore.original_core_compact_truncation_of_regular_boundary_cuffs Γ l hnc
    K hK hReg hPath hCharts hCuffs
  exact ⟨hInt,hGeo,FGCore.original_core_global_geometry_of_compact_truncation Γ l hnc hTrim⟩

end WP.V5.Stage1.StrongFGCore.Classical
