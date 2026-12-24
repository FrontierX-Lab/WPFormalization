import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckOrdinaryGap

/-! Noncommuting deck loops above a regular pointed limit. -/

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
theorem ordinary_returns (hn : 0 < n) (z : I → ℍ) {p : Point X₀} (hp : p o ∈ (pr).smoothLocus)
    (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p) :
    ∃ B > 0, ∀ᶠ j in L, ∃ a b : β, ¬ Commute a b ∧
      dist (z j) ((r j).val.hom a • z j) ≤ B ∧ dist (z j) ((r j).val.hom b • z j) ≤ B := by
  obtain ⟨δ,hδ,hd⟩ := ordinary_gap h i l u hx hu r he z hp ho hc
  obtain ⟨B,hB⟩ := noncommuting_bound h hn hδ
  refine ⟨max B 1,lt_max_of_lt_right zero_lt_one,?_⟩
  filter_upwards [hd] with j hj
  obtain ⟨c,d,hcd,h₁,h₂⟩ := hB (r j) (Y₀(u j)) _ (he j) (z j) hj
  obtain ⟨a,rfl⟩ := (lift (r j)).surjective c
  obtain ⟨b,rfl⟩ := (lift (r j)).surjective d
  refine ⟨a,b,fun hab => hcd (hab.map (lift (r j))),?_,?_⟩
  · rw [← lift_smul]
    exact h₁.trans (le_max_left _ _)
  rw [← lift_smul]
  exact h₂.trans (le_max_left _ _)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
