import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckStabilization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteWaist

/-! The forgotten waist has parabolic monodromy and smaller displacement in the correct chart. -/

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

theorem labelled_image (x : Model (WP.dimension g (n + 1))) (hx : x ∈ (Q i).coordinates.domain)
    {r : Raw} [Smooth (Y₁ x).prestable.projection] (e : UniformizedBy h₁ (Y₁ x) r) (z : ℍ)
    (t : Fin n) (a b : β) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (y : Model (WP.dimension g n)) (hy : y = m₀ x) :
    ∃ (_ : Smooth (Y₀ y).prestable.projection) (s : Old)
      (f : UniformizedBy h (Y₀ y) s) (w : ℍ) (d : Δ s),
      (∃ h' : d ∈ primitiveParabolics (Δ s),
        newPoint (Δ s) (Quotient.mk (parabolicCuspSetoid (Δ s)) ⟨d, h'⟩) = markedCentre s t) ∧
      dist w (d.val • w) ≤ dist z ((lift r (b * a)).val • z) ∧
      ∃ p : Point (L).curve, p ≫ (L).projection = ((F) i).point x ∧
        p ≫ (L).toLeft = ((e.choose.symm ((op r) z)).point ≫
          pullback.fst (G₁).prestable.projection (o₁ x)) ≫ (D₀).c ∧
        p ≫ (L).toRight = (f.choose.symm ((op s) w)).point ≫
          pullback.fst (G₀).prestable.projection (o₀ y) := by
  subst y
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    ‹Smooth (Y₁ x).prestable.projection›
  let _ := smooth_contract_iso h B
  let _ : Smooth (Y₀(m₀ x)).prestable.projection := by
    have hp : (Y₀(m₀ x)).prestable.projection =
        inv B.contract ≫ B.source.prestable.projection := by
      rw [← B.over_base,IsIso.inv_hom_id_assoc]
    rw [hp]
    infer_instance
  obtain ⟨s,f⟩ := uniformizes h (Y₀(m₀ x))
  obtain ⟨H,hH,hp⟩ := forget_lift h B e f
  obtain ⟨d,hd,he,hd'⟩ := Deletion.waist h B e f H hH.continuous hp t a b ha hb
  refine ⟨inferInstance,s,f,H z,d,⟨hd,he⟩,?_,?_⟩
  · rw [lift_smul,← hd']
    exact schwarz_pick hH _ _
  exact fixed_span (F) i hx _ (e.choose.symm ((op r) z)).ground _ (hp z)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
