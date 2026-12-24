import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNoncommuting
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortChamber
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSelectMotion

/-! The full pointed hyperbolic injectivity radius is bounded below at ordinary limits. -/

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


local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

include hx hu in
theorem ordinary_gap (z : I → ℍ) {p : Point X₀} (hp : p o ∈ (pr).smoothLocus)
    (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p) :
    ∃ δ > 0, ∀ᶠ j in L, ∀ c : Δ(r j), c ≠ 1 → δ ≤ dist (z j) (c • z j) := by
  classical
  by_contra! hb
  have hs (b : ℝ) (hb' : 0 < b) :
      ∃ (v : I → ℍ) (d : ∀ j, Δ(r j)), Converges (fun j => plane h i (he j) (v j)) L p ∧
        ∀ᶠ j in L, basicMotion (Δ(r j)) (d j) ∧ dist (v j) ((d j).val • v j) < 2 * b := by
    have ha := hb (2 * b) (by positivity)
    choose! d hd hd' using fun j (hj : ∃ c : Δ(r j), c ≠ 1 ∧
        dist (z j) (c • z j) < 2 * b) =>
      primitive_step (Δ(r j)) hj.choose_spec.1 (z j) hj.choose_spec.2
    exact ⟨z,d,hc,ha.mono fun j hj => ⟨hd j hj,hd' j hj⟩⟩
  obtain ⟨v,d,hv,hd,hd'⟩ := select_motion l (fun j => plane h i (he j)) p
    (fun j => Δ(r j)) hs
  have hn : ∀ᶠ j in l₀, d j ∉ primitiveParabolics (Δ(r j.2)) := by
    by_contra! hh
    exact not_short h i (thinFilter l) (fun j => u j.2) hx (hu.comp (thin_projection l))
      (fun j => r j.2) (fun j => he j.2) v p hp ho hv d hh hd'
  have ht := (hd.and hn).mono fun _ hh => (hh.1.resolve_left hh.2).1
  exact short_at_node h i (thinFilter l) (fun j => u j.2) hx (hu.comp (thin_projection l))
    (fun j => r j.2) (fun j => he j.2) v d ht hd' p hv hp

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
