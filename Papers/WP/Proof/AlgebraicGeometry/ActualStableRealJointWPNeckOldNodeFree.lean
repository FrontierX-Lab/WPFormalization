import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDescendMotion

/-! Degeneration of the retained component cannot arise solely from the deleted mark. -/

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

theorem old_node_free (u : I → C₀) {x : C₀} (hx : c₁ x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (t : Fin n) (hz : (Drop.sectionAt h t).coord i x = 0)
    (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j))
    (v : I → ℍ) (c : ∀ j, Δ(r j))
    (hd : Tendsto (fun j => dist (v j) ((c j).val • v j)) H₀ (𝓝 0))
    (hb : ∀ᶠ j in H₀, basicMotion (Δ(r j)) (c j))
    {ε : ℝ} (hε : 0 < ε) (hi : ∀ j, SinglePairOnly h t ε (r j))
    (s : I → Old) [∀ j, Smooth (Y₀(c₀ (M(u j)))).prestable.projection]
    (f : ∀ j, UniformizedBy h (Y₀(c₀ (M(u j)))) (s j)) (R : I → ℍ → ℍ)
    (hr : ∀ j v w, dist (R j v) (R j w) ≤ dist v w)
    (hk : ∀ j, ∀ t : Fin n, ∀ a b : β, pslConjugateOrInverse ((P₁).generator 0) a →
      pslConjugateOrInverse ((P₁).generator t.succ) b →
      ∃ d : Δ(s j), d ∈ primitiveParabolics (Δ(s j)) ∧
        ∀ z, R j ((r j).val.hom (b * a) • z) = d.val • R j z)
    {p : Point (G₀).prestable.curve} (hp : p o ∉ (π₀).smoothLocus)
    (hc : Converges (fun j => plane h idx (f j) (R j (v j))) H₀ p)
    (he : ∀ᶠ j in H₀, ∃ z : Point (L).curve,
      z ≫ (L).projection = ((F) i).point (c₁ (u j)) ∧
      z ≫ (L).toLeft = plane h₁ i (e j) (v j) ≫ (D₀).c ∧
      z ≫ (L).toRight = plane h idx (f j) (R j (v j))) : False := by
  have hx' : c₀ (M x) ∈ (P idx).coordinates.domain := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (F).mapsChart i hx
  have hu' := (c₁).continuous.continuousAt.tendsto.comp hu
  have hv := (c₀).symm.continuous.continuousAt.tendsto.comp
    ((((F).analytic i) _ hx).continuousAt.tendsto.comp hu')
  have hh := outside_cusp h i l u hx hu t hz r e v c hd _ hp hc he
  let N (j : I) (d : Δ(s j)) := d ∈ primitiveParabolics (Δ(s j)) ∧
    dist (R j (v j)) (d.val • R j (v j)) ≤ dist (v j) ((c j).val • v j)
  let d := fun j => Classical.epsilon (N j)
  have hf : ∀ᶠ j in H₀, N j (d j) := by
    filter_upwards [hh,hb,hd.eventually (gt_mem_nhds hε)] with j hj hj' hj''
    exact Classical.epsilon_spec (descend_motion h (hi j) (v j) (c j) hj' hj hj''
      (s j) (R j) (hr j) (hk j))
  exact not_short_node h idx l (fun j => M(u j)) hx' hv s f (fun j => R j (v j)) p hp hc
    d (hf.mono fun _ hj => hj.1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
        (Eventually.of_forall fun _ => dist_nonneg) (hf.mono fun _ hj => hj.2))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
