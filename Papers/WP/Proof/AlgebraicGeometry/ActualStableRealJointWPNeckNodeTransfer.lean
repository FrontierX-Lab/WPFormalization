import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckProjectedMark
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLanding
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmoothRead

/-! Forgetting one point transfers universal covering charts and contracts each labelled waist. -/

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

theorem node_transfer_point (x : V₁) (hx : x ∈ U₁)
    {r : Raw} [Smooth (Y₁(x)).prestable.projection] (e : UniformizedBy h₁ (Y₁(x)) r)
    {y : V₀} (hy : y = m₀ x) {s : Old} [Smooth (Y₀(y)).prestable.projection]
    (f : UniformizedBy h (Y₀(y)) s) :
    ∃ R : ℍ → ℍ, (∀ z w, dist (R z) (R w) ≤ dist z w) ∧
      (∀ z w, OrbitSurface.projection (Δ r) z = OrbitSurface.projection (Δ r) w →
        oldChart h f (R z) = oldChart h f (R w)) ∧
      (∀ z, (oldChart h f z).point ≫ pullback.fst (π₀) (o₀ y) ≠
          ((F) i).point x ≫ (F).position i → ∃ w, oldChart h f (R w) = oldChart h f z) ∧
      (∀ z, ∃ p : Point (L).curve, p ≫ (L).projection = ((F) i).point x ∧
        p ≫ (L).toLeft = ((oldChart h₁ e z).point ≫
          pullback.fst (G₁).prestable.projection (o₁ x)) ≫ (D₀).c ∧
        p ≫ (L).toRight = (oldChart h f (R z)).point ≫ pullback.fst (π₀) (o₀ y)) ∧
      ∀ (t : Fin n) (a b : β), pslConjugateOrInverse ((P₁).generator 0) a →
        pslConjugateOrInverse ((P₁).generator t.succ) b →
        ∃ c : Δ s, c ∈ primitiveParabolics (Δ s) ∧
          ∀ z, R (r.val.hom (b * a) • z) = c.val • R z := by
  subst y
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection := ‹Smooth (Y₁ x).prestable.projection›
  obtain ⟨R,hR,hp⟩ := forget_lift h B e f
  have HR (z) : oldChart h f (R z) = forgetPoint h B (oldChart h₁ e z) :=
    Surface.ext (hp z)
  refine ⟨R,schwarz_pick hR,?_,?_,?_,?_⟩
  · intro z w hz
    rw [HR,HR]
    exact congrArg (fun u => forgetPoint h B (e.choose.symm (oldPoint (Δ r) u))) hz
  · intro z hz
    have ho : oldChart h f z ≠ omittedMark h B := by
      intro he
      apply hz
      rw [he]
      exact landing_point h i hx
    obtain ⟨W,_,hw⟩ := restore_lift h B e f (fun _ => z) contMDiff_const (fun _ => ho)
    exact ⟨W UpperHalfPlane.I,by rw [HR,hw,forget_restore]⟩
  · intro z
    exact fixed_span (F) i hx _ (e.choose.symm ((op r) z)).ground _ (hp z)
  · intro t a b ha hb
    obtain ⟨c,hc,_,hh⟩ := Deletion.waist h B e f R hR.continuous hp t a b ha hb
    exact ⟨c,hc,hh⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
