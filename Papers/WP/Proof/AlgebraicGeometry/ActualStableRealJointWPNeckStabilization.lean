import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNodeSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeck

/-! A shrinking hyperbolic loop with a peripheral image specializes to a labelled node. -/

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
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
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

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "oldV" => RealModel (WP.dimension g n)
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "β" => Deck (Subtype.val R₁)
local notation "o" => IsLocalRing.closedPoint ℂ

theorem short_stabilization {I : Type} (l : Ultrafilter I) (u : I → V)
    {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x)) (t : Fin n) (r : I → Raw)
    [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j)) (z : I → ℍ)
    (c : ∀ j, Δ(r j)) (hc : ∀ᶠ j in (l : Filter I), 2 < |Matrix.trace (c j).val.val|)
    (hd : Tendsto (fun j => dist (z j) ((c j).val • z j)) (l : Filter I) (𝓝 0))
    (s : I → Old) [∀ j, Smooth (Y₀(c₀ (M(u j)))).prestable.projection]
    (f : ∀ j, UniformizedBy h (Y₀(c₀ (M(u j)))) (s j)) (w : I → ℍ)
    (d : ∀ j, Δ(s j))
    (ht : ∀ᶠ j in (l : Filter I), ∃ h' : d j ∈ primitiveParabolics (Δ(s j)),
      newPoint (Δ(s j)) (Quotient.mk (parabolicCuspSetoid (Δ(s j))) ⟨d j, h'⟩) =
        markedCentre (s j) t)
    (hd' : ∀ᶠ j in (l : Filter I), dist (w j) ((d j).val • w j) ≤ dist (z j) ((c j).val • z j))
    (he : ∀ᶠ j in (l : Filter I), ∃ p : Point (L).curve,
      p ≫ (L).projection = ((F) i).point (c₁ (u j)) ∧
      p ≫ (L).toLeft = plane h₁ i (e j) (z j) ≫ (D₀).c ∧
      p ≫ (L).toRight = plane h idx (f j) (w j)) :
    (Drop.sectionAt h t).coord i x = 0 := by
  have h₀ : c₁ x ∈ (domains h₁ i).coordinates.domain := ((Drop.select h).choose i).inside hx
  have hu' := (c₁).continuous.continuousAt.tendsto.comp hu
  obtain ⟨p,hp⟩ := plane_near h₁ i l u h₀ hu r e z
  have hp' := centre_limit h₁ i l u r e hp
  have hn := short_at_node h₁ i l u h₀ hu r e z c hc hd p hp'
  have hx' : c₀ (M x) ∈ (P idx).coordinates.domain := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (F).mapsChart i hx
  have hv := (c₀).symm.continuous.continuousAt.tendsto.comp
    ((((F).analytic i) _ hx).continuousAt.tendsto.comp hu')
  obtain ⟨q,hq⟩ := plane_near h idx l (fun j => M(u j)) hx' hv s f w
  have hq' := centre_limit h idx l (fun j => M(u j)) s f hq
  have hb := short_cusp_limit h idx l (fun j => M(u j)) hx' hv s f w q t hq' d ht
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun _ => dist_nonneg) hd')
  rw [ContinuousLinearEquiv.apply_symm_apply] at hb
  rw [hb] at hq'
  have h' := node_span h i l _ hx hu' t p hn _ _ hp' hq' he
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h'


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
