import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLiftRetained

/-! Small axial motions arising from labelled collisions descend to parabolics. -/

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

theorem outside_cusp (u : I → C₀) {x : C₀} (hx : c₁ x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (t : Fin n) (hz : (Drop.sectionAt h t).coord i x = 0)
    (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j))
    (v : I → ℍ) (c : ∀ j, Δ(r j))
    (hd : Tendsto (fun j => dist (v j) ((c j).val • v j)) H₀ (𝓝 0))
    (b : I → Point (G₀).prestable.curve)
    {p : Point (G₀).prestable.curve} (hp : p o ∉ (π₀).smoothLocus)
    (hb : Converges b H₀ p)
    (he : ∀ᶠ j in H₀, ∃ z : Point (L).curve,
      z ≫ (L).projection = ((F) i).point (c₁ (u j)) ∧
      z ≫ (L).toLeft = plane h₁ i (e j) (v j) ≫ (D₀).c ∧
      z ≫ (L).toRight = b j) :
    ∀ᶠ j in H₀, c j ∉ primitiveParabolics (Δ(r j)) := by
  have h₀ : c₁ x ∈ (domains h₁ i).coordinates.domain := ((Drop.select h).choose i).inside hx
  by_contra! hpar
  obtain ⟨k,hk⟩ := one_mark h₁ l r c hpar
  obtain ⟨q,hq⟩ := plane_near h₁ i l u h₀ hu r e v
  have hq' := centre_limit h₁ i l u r e hq
  have hh := short_cusp_limit h₁ i l u h₀ hu r e v q k hq' c hk hd
  rw [hh] at hq'
  exact hp (retained_mark_regular h i l _ hx ((c₁).continuous.continuousAt.tendsto.comp hu)
    t (by rwa [ContinuousLinearEquiv.symm_apply_apply]) k _ b hq' hb he)

theorem descend_motion {r : Raw} {t : Fin n} {ε : ℝ} (hs : SinglePairOnly h t ε r)
    (z : ℍ) (c : Δ r) (hb : basicMotion (Δ r) c)
    (hc : c ∉ primitiveParabolics (Δ r)) (hd : dist z (c.val • z) < ε)
    (s : Old) (R : ℍ → ℍ) (hr : ∀ v w, dist (R v) (R w) ≤ dist v w)
    (hk : ∀ t : Fin n, ∀ a b : β, pslConjugateOrInverse ((P₁).generator 0) a →
      pslConjugateOrInverse ((P₁).generator t.succ) b →
      ∃ d : Δ s, d ∈ primitiveParabolics (Δ s) ∧ ∀ z, R (r.val.hom (b * a) • z) = d.val • R z) :
    ∃ d : Δ s, d ∈ primitiveParabolics (Δ s) ∧ dist (R z) (d.val • R z) ≤ dist z (c.val • z) := by
  have ha := hb.resolve_left hc
  obtain ⟨a,b,ha,hb,he,_,_⟩ := single_step h hs z c ha.1 ha.2 hd
  obtain ⟨d,hp,hh⟩ := hk t a b ha hb
  refine ⟨d,hp,?_⟩
  rw [← he,lift_smul,← hh]
  exact hr _ _


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
