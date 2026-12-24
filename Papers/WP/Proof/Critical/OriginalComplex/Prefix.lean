import Papers.WP.Proof.Critical.OriginalComplex.Whole
import Papers.WP.Proof.Critical.ActualPhysicalClusterProbabilityComparison
import Papers.WP.Proof.Critical.OriginalIntersections.Skeleton
import Papers.WP.Proof.Critical.ShortConfigurationNonsimpleMajorant
import Papers.WP.Proof.Critical.CutBoundedFamilyRate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalComplex
open Set WP.External WP.External.PantsCluster WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.ShortBorderedSingleCurveGeometry WP.Critical WP.Critical.PantsCluster
open WP.Critical.ShortConfiguration WP.V5.Stage1.NonsimpleArea WP.RandomGeometry MeasureTheory Filter
open scoped Classical ENNReal NNReal _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Concrete actual comparison event, using the proved physical cut-catalogue
majorants. This numerical Borel event is not a desired geometric predicate. -/
def actualBadSet (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} (L : ℝ≥0) : Set (G.Moduli g n (fun _=>0)) :=
  physicalSpectrumComparisonBadSet T L
    (fun X=>nonsimpleCutMajorant T X L)
    (fun X=>OriginalIntersections.majorant T X 2 (2*(L:ℝ)))

/-- The actual new linear-cap catalogue majorant has vanishing mean in the
critical regime. No comparison with the unsupported segment-scale cap is used. -/
theorem intersecting_majorant_mean_zero
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (L : ℝ) (hL : 0≤L) (n : ℕ→ℕ) (c : ℝ) (hc : 0<c)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    Tendsto (fun g=>∫⁻X,OriginalIntersections.majorant T X r L
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have hD : 0<(OriginalIntersections.multiplicity r L:ℝ):=
    Nat.cast_pos.mpr (OriginalIntersections.multiplicity_pos r L)
  simpa only [OriginalIntersections.majorant,ENNReal.ofReal_natCast] using
    critical_boundedComplexCutFamilyCount_weighted_tendsto_zero T MI
      (OriginalIntersections.multiplicity r L) hD (OriginalIntersections.cutCap r L)
      (3*(r:ℝ)*L) (by positivity) n c hc hn

variable (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

/-- OWN physical prefix comparison and vanishing Borel bad-event probability.
All actual geometric assignment/coverage is supplied by existing proved
same-cut consumers; both catalogue dominations are proved internally. -/
theorem actual_prefix_comparison
    (F : Family.{u,w}) (D : DeformationClassics F) (U : UniquenessClassics F)
    (FB : ∀s,PrimitiveBoundaryClassics (F.model s) (F.boundary s))
    (FL : ∀s,BorderedLoopStraighteningClassics (F.model s) (F.boundary s))
    (FP : ∀s,BorderedPeripheralClassics (F.model s) (F.boundary s))
    (FS : ∀s,BorderedSingleCurveBoundaryClassics (F.model s) (F.boundary s))
    (MI : MirzakhaniIntegration G H T) (n : ℕ→ℕ) (c : ℝ) (hc : 0<c)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    (∀L : ℝ≥0,∀ᶠg in atTop,MeasurableSet (actualBadSet T (g:=g) (n:=n g) L)) ∧
    (∀L : ℝ≥0,∀ᶠg in atTop,∀X:G.Moduli g (n g) (fun _=>0),X∉actualBadSet T L→
      (physicalPrimitiveLengthPointMeasure H X).toMeasure.restrict (Iic L)=
        ((nonseparatingLengthPointMeasure T X).toMeasure+
          clusterMeasure F (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L)) ∧
    (∀L : ℝ≥0,Tendsto (fun g=>(wpProbability G g (n g)).real (actualBadSet T L)) atTop (𝓝 0)) := by
  let S:=originalSingleCurvePieces A T AC
  let SC:=original_companions A T AC Cuts
  apply critical_actual_physical_prefix_comparison_of_majorants A T AC Cuts S SC F D U
    (fun {_g _n _k} o X κ hκ q=>
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).1)
    (fun {_g _n _k} o X κ hκ q=>Classical.choice
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).2.1)
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
    (fun {_g _n _k} o X κ hκ q=>Classical.choice
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).2.2)
    FB FL FP FS MI n c hc hn
    (fun L _ X=>nonsimpleCutMajorant T X L)
    (fun L _ X=>OriginalIntersections.majorant T X 2 (2*(L:ℝ)))
  · intro L
    exact Eventually.of_forall (fun _=>nonsimpleCutMajorant_measurable T MI L)
  · intro L
    exact Eventually.of_forall (fun _=>measurable_const.mul (boundedComplexCutFamilyCount_measurable T MI _ _))
  · intro L
    filter_upwards [eventually_ge_atTop (singleRecordingEdgeCap L+Nat.ceil (singleRecordingEulerCap L)+3),
      eventually_ge_atTop (2:ℕ)] with g hcap hg2 X
    exact nonsimpleNonPantsCount_le_actual_cut_majorant A T AC X S
      (show WP.Stable g (n g) by unfold WP.Stable;omega) L Cuts SC hcap
  · intro L
    filter_upwards [eventually_ge_atTop (OriginalIntersections.cutCap 2 (2*(L:ℝ))+
      Nat.ceil (OriginalIntersections.eulerCap 2 (2*(L:ℝ)))+3)] with g hg X
    exact OriginalIntersections.count_le_majorant A T AC Cuts
      WP.Geometry.Classical.bordered_geodesic_classics X 2 (2*(L:ℝ)) hg
  · intro L
    exact critical_nonsimpleCutMajorant_tendsto_zero T MI L L.2 n c hc hn
  · intro L
    exact intersecting_majorant_mean_zero T MI 2 (2*(L:ℝ)) (by positivity) n c hc hn

end WP.V5.Stage1.OriginalComplex
