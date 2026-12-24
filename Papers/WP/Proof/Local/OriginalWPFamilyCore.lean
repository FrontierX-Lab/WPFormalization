import Papers.WP.Proof.Local.OriginalWPFamilyGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCoreCorrespondence
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCommonMetricProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualIntermediatePublishedNormalization

/-! Transfer from the physical labelled grid to the original WP sphere and its rescalings. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGeometry InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteGraftBorel FiniteMarkedBorel FiniteUniformRootMark
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking
open WP.Probability.SpineClassicalProposal
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Probability.Wiener WP.V5.Brownian.BC.OriginalSourceFCLT
open WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open FiniteForestGeometry WP.V5.Stage1.NativeQuotient
open WP.V5.Local.AreaRootedClasses WP.V5.Local.AreaRootedBalls
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.Representation WP.V5.Local.InvariantLaw WP.V5.Local.HyperbolicLaw

/-- The retained cores admit a correspondence with vanishing distortion. -/
theorem originalWPFiniteCorrespondence (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (actual_finite_core_correspondence_of_BC_coupled_leaf_grid_sources
      actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)) :=
  actual_finite_core_correspondence_of_BC_coupled_leaf_grid_sources
    actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)

/-- The root and full area use the same shared metric on each finite realization. -/
theorem originalWPSharedMetric (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (actual_finite_shared_metric_of_BC_coupled_leaf_grid_sources
      actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)) :=
  actual_finite_shared_metric_of_BC_coupled_leaf_grid_sources
    actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)

/-- The original joint family satisfies both marked finite-sphere limits. -/
theorem originalWPFinitaryLimit (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (actual_finite_marked_Y13_of_BC_coupled_leaf_grid_sources
      actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)) :=
  actual_finite_marked_Y13_of_BC_coupled_leaf_grid_sources
    actualFiniteWPNormalizedGeometrySource normalizedFiniteSnakeLaw
      (originalWPFamilyGrid hMin)

/-- The intermediate-size distance, mass and projected law use the same sphere. -/
theorem originalWPIntermediateNormalization (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (actual_intermediate_wp_normalization_of_published_coding
      W₀ originalWPRelabeling wpShapeStable originalWPDictionary hMin
      ae_original_normalizedExcursion_interior original_raw_coding_limit) :=
  actual_intermediate_wp_normalization_of_published_coding
    W₀ originalWPRelabeling wpShapeStable originalWPDictionary hMin
    ae_original_normalizedExcursion_interior original_raw_coding_limit

end WP.V5.Brownian.BC.WPQStarClassCoupling
