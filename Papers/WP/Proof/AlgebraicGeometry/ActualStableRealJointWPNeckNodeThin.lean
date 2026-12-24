import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSelectMotion

/-! Extract small primitive motions through a genuine contracting map of marked surfaces. -/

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


local notation "O₀" j:max z:max => plane h i (he j) z
local notation "l₀" => (thinFilter l : Filter (ℝ × I))
variable {g' n' : ℕ} (h' : 2 < 2 * g' + n')
    (s : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g' n' h') 0)
    (Y : I → Physical.Object g' n')
    [∀ j, Smooth (Y j).prestable.projection] (e : ∀ j, UniformizedBy h' (Y j) (s j))
local notation "π₀" j:max => OrbitSurface.projection (Δ(s j))
variable (R : I → ℍ → ℍ)
    (hr : ∀ j, ∀ z w, dist (R j z) (R j w) ≤ dist z w)
    (ha : ∀ j, ∀ z w, OrbitSurface.projection (linearGroup (markedImage (s j))) z =
        OrbitSurface.projection (linearGroup (markedImage (s j))) w →
      plane h i (he j) (R j z) = plane h i (he j) (R j w))


def MotionLimit {X : Scheme.{0}} (A : I → ℍ → Point X) (p : Point X) (M : I → Subgroup SL₂) :=
    ∃ (v : ℝ × I → ℍ) (d : ∀ j : ℝ × I, M j.2),
      Converges (fun j => A j.2 (v j)) l₀ p ∧
      (∀ᶠ j in l₀, basicMotion (M j.2) (d j)) ∧
      Tendsto (fun j => dist (v j) ((d j : SL₂) • v j)) l₀ (𝓝 0)

include hx hu e hr ha in
theorem node_thin {z w : I → ℍ} {p q : Point X₀} (hp : p O ∉ (pr).smoothLocus)
    (hq : q O ∈ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (R j (z j))) L p)
    (hd : Converges (fun j => plane h i (he j) (R j (w j))) L q) :
    MotionLimit l (fun j y => plane h i (he j) (R j y)) p (fun j => Δ(s j)) := by
  have ht := node_remote h i l u hx hu r he h' s R hr ha (z := z) (w := w)
    (p := p) (q := q) hp hq hc hd
  exact select_motion l (fun j y => plane h i (he j) (R j y)) p (fun j => Δ(s j))
    (fun _ hb => fixed_scale h i l u hx hu r he h' s Y e R hr (z := z)
    (w := w) (p := p) hp hc ht hb)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
