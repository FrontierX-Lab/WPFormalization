import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingAvoid
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyRegular

/-! Choose convergent actual representations over any sequence of smooth fibres in a chart. -/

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

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve Q i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

variable (k : Index (families h))
local notation "Y" y:max => Pieces.curve (domains h) k ((c₀) y)
open Physical

theorem smooth_read {x : V} (hx : x ∈ smoothOpen h k) :
    ∃ f : V → Old, ContinuousAt f x ∧
      ∀ᶠ y in 𝓝 x, ∃ _ : Smooth (Y y).prestable.projection, UniformizedBy h (Y y) (f y) := by
  let _ := hx.2
  obtain ⟨flow, _⟩ := Surface.Path.controlled_flow h k x hx
  refine ⟨flow.f, flow.regular.continuous, ?_⟩
  filter_upwards [flow.target] with y hy
  obtain ⟨hy, _, hu, _⟩ := hy
  exact ⟨hy, hu⟩

theorem smooth_limit {x : V} (hx : x ∈ smoothOpen h k)
    (u : I → V) (hu : Tendsto u H₀ (𝓝 x)) [∀ j, Smooth (Y(u j)).prestable.projection] :
    ∃ (s : I → Old) (τ : Old), Tendsto s H₀ (𝓝 τ) ∧
      (@UniformizedBy g n h (Y x) hx.2 τ) ∧ ∀ j, UniformizedBy h (Y(u j)) (s j) := by
  classical
  obtain ⟨f, hf, he⟩ := smooth_read h k hx
  let s (j : I) := if UniformizedBy h (Y(u j)) (f (u j)) then f (u j)
    else (uniformizes h (Y(u j))).choose
  refine ⟨s, f x, ?_, he.self_of_nhds.choose_spec, fun j => ?_⟩
  · refine (hf.tendsto.comp hu).congr' ?_
    filter_upwards [hu.eventually he] with j hj
    exact (ite_eq_left hj.choose_spec).symm
  · unfold s
    split
    · assumption
    · exact (uniformizes h (Y(u j))).choose_spec

theorem kept_smooth {x : V₁} (hx : x ∈ U₁) [Smooth (Y₁ x).prestable.projection]
    {y : V₀} (hy : y = m₀ x) : Smooth (Y₀ y).prestable.projection := by
  subst y
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection := ‹Smooth (Y₁ x).prestable.projection›
  let _ := smooth_contract_iso h B
  have hp : (Y₀(m₀ x)).prestable.projection =
      inv B.contract ≫ B.source.prestable.projection := by
    rw [← B.over_base, IsIso.inv_hom_id_assoc]
  rw [hp]
  infer_instance


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
