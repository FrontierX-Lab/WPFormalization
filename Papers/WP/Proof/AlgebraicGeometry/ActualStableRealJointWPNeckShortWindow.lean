import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortChamber
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMirrorPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadSet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorAxis

/-! All bounded returning words in a regular part survive simultaneous degeneration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] PointedPrestableFamily.lfp PointedPrestableFamily.proper


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing Brody
open Physical.Surgery
local notation "β" => Deck (Subtype.val R₀)

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)
variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Reflection Developing.Mirror
open WP.V5.Local.CoreMarking
local notation "o₀" => UpperHalfPlane.I

theorem preconnected_window (B : ℝ) :
    ∃ R : ℝ, ∀ z : ℍ, ∃ U : Set ℍ, IsPreconnected U ∧ U.Nonempty ∧
      closedBall z B ⊆ U ∧ U ⊆ closedBall z R := by
  obtain ⟨a,ha,hh⟩ := readSet_exhausts (isCompact_closedBall o₀ B)
  obtain ⟨W,hW,hW'⟩ := readSet_compact ha
  obtain ⟨R,hR⟩ := hW.isBounded.subset_closedBall o₀
  refine ⟨R,fun z => ?_⟩
  let A := z.toSL2R
  have hz : A • o₀ = z := UpperHalfPlane.toSL2R_smul_I z
  have hn : (readSet a).Nonempty := by
    rw [← radialHalf_range ha]
    exact Set.range_nonempty _
  refine ⟨(fun y : ℍ => A • y) '' readSet a,(readSet_connected ha).image _
    (continuous_const_smul A).continuousOn,hn.image _,?_,?_⟩
  · intro y hy
    refine ⟨A⁻¹ • y,hh ?_,smul_inv_smul _ _⟩
    rw [mem_closedBall,← (isometry_smul ℍ A).dist_eq,smul_inv_smul,hz]
    exact mem_closedBall.mp hy
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_closedBall,← hz,(isometry_smul ℍ A).dist_eq]
  exact mem_closedBall.mp (hR (hW' hy))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
