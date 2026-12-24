import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNodeSpread

/-! An arbitrary bounded radius at the translated centre still specializes to the same node. -/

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

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))


open IsManifold
variable (S : I → SL(2, ℝ))
local notation "germ" a:max j:max => (fun w : ℂ => plane h i (he j) (S j • recenter a w))


include hx hu in
theorem translated_node {p : Point X₀} (hp : p O ∉ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (S j • UpperHalfPlane.I)) L p) (b : ℍ) :
    Converges (fun j => plane h i (he j) (S j • b)) L p := by
  have hh : UpperHalfPlane.I ∈ shifted_locus h i l u r he S p := hc
  change b ∈ shifted_locus h i l u r he S p
  rw [(shifted_connected h i l u hx hu r he S p hp).eq_univ ⟨_,hh⟩]
  trivial

include hx hu in
theorem nearby_node (z w : I → ℍ) {p : Point X₀}
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (hb : Tendsto (fun j => dist (z j) (w j)) L (𝓝 0)) :
    Converges (fun j => plane h i (he j) (w j)) L p := by
  obtain ⟨q,hq⟩ := plane_near h i l u hx hu r he z
  have hqp : q = p := (centre_limit h i l u r he hq).unique pr hc
  subst q
  exact follows h i l u r he hq hb

include hx hu in
theorem node_spread {z w : I → ℍ} {p : Point X₀} (hp : p O ∉ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    {D : ℝ} (hb : ∀ᶠ j in L, dist (z j) (w j) ≤ D) :
    Converges (fun j => plane h i (he j) (w j)) L p := by
  obtain ⟨b,hb'⟩ := compact_shift l z w hb
  refine nearby_node h i l u hx hu r he (fun j => (z j).toSL2R • b) w ?_ hb'
  refine translated_node h i l u hx hu r he (fun j => (z j).toSL2R) hp ?_ b
  simpa only [UpperHalfPlane.toSL2R_smul_I] using hc


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
