import Papers.WP.Proof.Local.OriginalWPFamilyCore
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeRerootLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedLifetime

/-! Theorems 21.1 and 21.2 on the particular joint WP family. -/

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

/-- Both WP limits on the actual finite and area-rooted infinite sources. -/
theorem originalWPTheorem21_1 (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (actual_Theorem21_1_of_BC24_and_native_lifetime_density
      originalNormalizedFiniteContourReroot hMin original_raw_coding_limit
      quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource
      (Classical.choice supportedRealizations_nonempty) B₀ W₀ wpShapeStable
      originalWPDictionary originalWPRelabeling) :=
  actual_Theorem21_1_of_BC24_and_native_lifetime_density
    originalNormalizedFiniteContourReroot hMin original_raw_coding_limit
    quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource
    (Classical.choice supportedRealizations_nonempty) B₀ W₀ wpShapeStable
    originalWPDictionary originalWPRelabeling

/-- The volume consequence with its separate radial regularity input. -/
theorem originalWPCorollary21_2_of_radial_ac (hMin : PublishedBrownianMinimumDistanceLaw)
    (hRadial : ∀ᵐ w ∂(originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure,
      PlaneRadialAbsoluteContinuity w) :
    type_of% (actual_Corollary21_2_of_BC24_and_native_lifetime_density
      originalNormalizedFiniteContourReroot hMin original_raw_coding_limit
      quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource
      (Classical.choice supportedRealizations_nonempty) B₀ W₀ wpShapeStable
      originalWPDictionary originalWPRelabeling hRadial) :=
  actual_Corollary21_2_of_BC24_and_native_lifetime_density
    originalNormalizedFiniteContourReroot hMin original_raw_coding_limit
    quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource
    (Classical.choice supportedRealizations_nonempty) B₀ W₀ wpShapeStable
    originalWPDictionary originalWPRelabeling hRadial

end WP.V5.Brownian.BC.WPQStarClassCoupling
