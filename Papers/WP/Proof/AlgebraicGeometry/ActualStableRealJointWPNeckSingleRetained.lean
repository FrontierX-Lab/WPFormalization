import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNewMotion

/-! A single shrinking collision cannot account for a retained node. -/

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

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.WeilPetersson
open Axial Axial.Classification
local notation "β" => Deck (Subtype.val R₁)
local notation "C₀" => RealModel (WP.dimension g (n + 1))
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

theorem single_only_retained (u : I → C₀) {x : C₀} (hx : c₁ x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (hv : ∀ j, c₁ (u j) ∈ U₁) (t : Fin n)
    (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j))
    (hn : ¬ Smooth (Y₀(m₀ (c₁ x))).prestable.projection)
    {ε : ℝ} (hε : 0 < ε) (hi : ∀ j, SinglePairOnly h t ε (r j)) : False := by
  have hn' : ¬ Smooth (Y₁(c₁ x)).prestable.projection := by
    intro hs
    let _ : Smooth ((Q).curve i (c₁ x)).prestable.projection := hs
    exact hn (kept_smooth h i hx rfl)
  have hz := single_collision h i l u hx hu hv t r e hn' hε hi
  have hy (j) : c₀ (M(u j)) = m₀ (c₁ (u j)) := ContinuousLinearEquiv.apply_symm_apply _ _
  let _ : ∀ j : I, Smooth (Y₀(c₀ (M(u j)))).prestable.projection :=
    fun j => by
      let _ : Smooth ((Q).curve i (c₁ (u j))).prestable.projection :=
        inferInstanceAs (Smooth (Y₁(c₁ (u j))).prestable.projection)
      exact kept_smooth h i (hv j) (hy j)
  choose s f using fun j => uniformizes h (Y₀(c₀ (M(u j))))
  choose R hr heq hs he hk using fun j =>
    node_transfer_point h i _ (hv j) (e j) (hy j) (f j)
  obtain ⟨p,hp,v,d,hc,hb,hd⟩ := new_motion h i l u hx hu t hz r e hn s f R hr heq hs
  let _ : ∀ j : ℝ × I, Smooth (Y₁(c₁ (u j.2))).prestable.projection :=
    fun _ => inferInstance
  let _ : ∀ j : ℝ × I, Smooth (Y₀(c₀ (M(u j.2)))).prestable.projection :=
    fun _ => inferInstance
  exact old_node_free h i (thinFilter l) (fun j => u j.2) hx (hu.comp (thin_projection l))
    t hz (fun j => r j.2) (fun j => e j.2) v d hd hb hε (fun j => hi j.2)
    (fun j => s j.2) (fun j => f j.2) (fun j => R j.2)
    (fun j => hr j.2) (fun j => hk j.2) (p := p) hp hc
    (Eventually.of_forall fun j => he j.2 (v j))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
