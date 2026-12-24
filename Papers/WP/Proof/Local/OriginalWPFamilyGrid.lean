import Papers.WP.Proof.Local.AngularSecondIdentification
import Papers.WP.Proof.Local.ActualAreaEndpoints
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualMeasuredPhysicalCuspRelabel
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridFromPublishedRawCoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedExcursion

/-! The original finite WP sources and their signed contour grid. -/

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

/-- The two auxiliary markings and the retained leaves are stable at every size. -/
theorem wpShapeStable (k : ℕ) : WP.Stable 0 ((k+1)+2) := by
  unfold WP.Stable
  omega

/-- The same positive WP family supplies the physical labelled finite surfaces. -/
def originalWPDictionary (k : ℕ) :
    ClassicalFiniteWPDictionary B₀ (k+1) (wpShapeStable k)
      ((W₀).typeData 0 ((k+1)+2) (wpShapeStable k)) actualFiniteWPNormalizedGeometrySource :=
  actualFiniteWPDictionary ((W₀).typeData 0 ((k+1)+2) (wpShapeStable k))

/-- The puncture permutation acts on the actual measured finite family. -/
theorem originalWPRelabeling : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling W₀ :=
  WP.V5.CuspOpening.classicalWPPhysicalCuspRelabeling_of_native_pants W₀ J₀

/-- The coupled grids on the actual WP family require only the minimum-distance identity. -/
theorem originalWPFamilyGrid (hMin : PublishedBrownianMinimumDistanceLaw) :
    BCFiniteCoupledLeafGridSources actualFiniteWPNormalizedGeometrySource
      normalizedFiniteSnakeLaw :=
  bcFiniteCoupledLeafGridSources_of_published_raw_coding_weak W₀ originalWPRelabeling
    wpShapeStable originalWPDictionary hMin ae_original_normalizedExcursion_interior
    original_raw_coding_limit

end WP.V5.Brownian.BC.WPQStarClassCoupling
