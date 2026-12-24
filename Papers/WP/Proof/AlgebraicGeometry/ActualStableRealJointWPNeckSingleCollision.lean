import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSingleStep

/-! If only the designated labelled pair can be short, every degeneration lies on its section. -/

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

theorem single_collision (u : I → C₀) {x : C₀} (hx : c₁ x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (hv : ∀ j, c₁ (u j) ∈ U₁) (t : Fin n)
    (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j))
    (hn : ¬ Smooth (Y₁(c₁ x)).prestable.projection) {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ j, SinglePairOnly h t ε (r j)) : (Drop.sectionAt h t).coord i x = 0 := by
  obtain ⟨v,d,hv',hd⟩ := small_axial h₁ i l u (((Drop.select h).choose i).inside hx) hu r e hn
  let B := {j : ℝ × I | ∃ a b : β, pslConjugateOrInverse ((P₁).generator 0) a ∧
    pslConjugateOrInverse ((P₁).generator t.succ) b ∧
    0 < physicalLength ((r j.2).val.hom (b * a)) ∧
    physicalLength ((r j.2).val.hom (b * a)) ≤ dist (v j) ((d j).val • v j)}
  let f : B → ℝ × I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hb : range f ∈ thinFilter l := by
    rw [show range f = B from Subtype.range_coe]
    change ∀ᶠ j in l₀, j ∈ B
    filter_upwards [hv',hd.eventually (gt_mem_nhds hε)] with j hj hj'
    obtain ⟨a,b,ha,hb,_,hp,hh⟩ := single_step h (hi j.2) (v j) (d j) hj.1 hj.2 hj'
    exact ⟨a,b,ha,hb,hp,hh⟩
  let k := (thinFilter l).comap hf hb
  have ht : Tendsto f (k : Filter B) l₀ := by
    unfold k
    rw [Ultrafilter.coe_comap]
    exact tendsto_comap
  choose a b ha hb hp hh using fun j : B => j.property
  let ι (j : B) := (f j).2
  let _ : ∀ j : B, Smooth (Y₁(c₁ (u (ι j)))).prestable.projection := fun _ => inferInstance
  refine short_collision h i k (fun j => u (ι j)) hx (hu.comp ((thin_projection l).comp ht))
    (fun j => hv (ι j)) t (fun j => r (ι j)) (fun j => e (ι j)) a b ha hb hp ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hd.comp ht)
    (Eventually.of_forall fun j => (hp j).le) (Eventually.of_forall hh)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
