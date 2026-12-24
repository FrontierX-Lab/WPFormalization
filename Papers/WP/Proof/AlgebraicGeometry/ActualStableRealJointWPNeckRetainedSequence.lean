import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmoothRead

/-! Specialize compact transfer to any landing at a smooth retained curve. -/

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

theorem retained_sequence (z : I → V₁) {x : V₁} (hx : x ∈ U₁)
    (hz : Tendsto z H₀ (𝓝 x)) (hz' : ∀ j, z j ∈ U₁) (t : Fin n)
    (ht : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0)
    [Smooth (Y₀(m₀ x)).prestable.projection]
    (r : I → Raw) [∀ j, Smooth (Y₁(z j)).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(z j)) (r j)) :
    ∃ (s : I → Old) (τ : Old), Tendsto s H₀ (𝓝 τ) ∧ UniformizedBy h (Y₀(m₀ x)) τ ∧
      ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in H₀, Avoiding h (s j) (r j) K := by
  let u := fun j => (c₀).symm (m₀ (z j))
  let w := (c₀).symm (m₀ x)
  have hw : w ∈ Physical.smoothOpen h (idx) := by
    change c₀ w ∈ dom ∧ Smooth (Y₀(c₀ w)).prestable.projection
    rw [show c₀ w = m₀ x from (c₀).apply_symm_apply _]
    exact ⟨(F).mapsChart i hx, inferInstance⟩
  have hy (j : I) : c₀ (u j) = m₀ (z j) := (c₀).apply_symm_apply _
  let _ : ∀ j, Smooth (Y₀(c₀ (u j))).prestable.projection :=
    fun j => kept_smooth h i (hz' j) (hy j)
  have hu : Tendsto u H₀ (𝓝 w) :=
    ((c₀).symm.continuous.tendsto _).comp (((F).analytic i x hx).continuousAt.tendsto.comp hz)
  obtain ⟨s, τ, hs, hf, hj⟩ := smooth_limit h l (idx) hw u hu
  refine ⟨s, τ, hs, ?_, fun K hK =>
    avoids_near h i l z hx hz hz' t ht r e u hw hu ((c₀).apply_symm_apply _) hy s hj hs hK⟩
  unfold w at hf
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hf
  exact hf


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
