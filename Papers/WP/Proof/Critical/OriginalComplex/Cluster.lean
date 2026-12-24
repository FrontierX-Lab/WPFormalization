import Papers.WP.Proof.Critical.OriginalComplex.Prefix
import Papers.WP.Proof.Critical.PhysicalClusterConvergence
import Papers.WP.Proof.Probability.Laplace.PointMeasureConvergence
import Papers.WP.Proof.Probability.TwoColorRestrictionIndependence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalComplex
open WP.External WP.External.PantsCluster WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.ShortBorderedSingleCurveGeometry WP.Critical WP.Critical.PantsCluster
open Filter
open scoped _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

/-- Exact original critical_cluster_without_global_segment conclusion and
normal context. The actual prefix bad event and both pointwise/mean bounds
are constructed; no old global segment cap or new statistical field is used. -/
theorem original_critical_cluster
    (F : Family.{u,w}) (D : DeformationClassics F) (U : UniquenessClassics F)
    (FB : ∀s,PrimitiveBoundaryClassics (F.model s) (F.boundary s))
    (FL : ∀s,BorderedLoopStraighteningClassics (F.model s) (F.boundary s))
    (FP : ∀s,BorderedPeripheralClassics (F.model s) (F.boundary s))
    (FS : ∀s,BorderedSingleCurveBoundaryClassics (F.model s) (F.boundary s))
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    CriticalPhysicalClusterLimit H F D FB FL WP.Topology.PlanarJordan.classics
      WP.Topology.PlanarRegions.classics FP FS n c := by
  obtain ⟨hA,hprefix,hbad⟩:=actual_prefix_comparison A T AC Cuts F D U FB FL FP FS MI n c hc hn
  apply critical_physicalClusterLimit_of_short_intersections_and_prefix_comparison T MI RG
    F D FB FL WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics FP FS
    WP.Probability.twoColorPoissonRestrictionIndependence
    WP.Probability.pointMeasureLaplaceConvergence_proved n c hc hn _
    (fun L g=>actualBadSet T (g:=g) (n:=n g) L) hA hprefix hbad
  intro r _hr L hL
  exact OriginalIntersections.intersections_tendsto_zero A T AC Cuts
    WP.Geometry.Classical.bordered_geodesic_classics MI r L hL c hc n hn

end WP.V5.Stage1.OriginalComplex
