import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheet

/-! Recover the marked old-fibre chart inside the punctured uniformization. -/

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
local notation "P₀₀" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P₀₀ idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀₀ idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀₀ idx)) y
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

open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification

local notation "X₁" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "pr₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "pr₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "old" y:max => m₀ (c₁ y)

local notation "W" => Model (WP.dimension g n)
local notation "E" => W × ℂ
local notation "Germ" => System.FamilyGerm (P := domains h) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve}
    {c : Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

variable {y : RealModel (WP.dimension g (n + 1))}
    (hy : complexify (WP.dimension g (n + 1)) y ∈ (Drop.source h i).coordinates.domain)
local notation "Y" => Y₀(old y)
local notation "U" => Y₁(c₁ y)
local notation "p" => o₀(old y)
local notation "j₀" => pullback.fst pr₀ (p)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst pr₁ (o₁(c₁ y))

include hy in
theorem waist_disk_surface [Smooth (Y).prestable.projection] {R : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) R, Germ H c (old y, w)) :
    ∃ G : ℂ → Surface h (Y), ∀ w ∈ closedBall (0 : ℂ) R,
      ContinuousAt G w ∧ (G w).point ≫ j₀ = H (old y, w) := by
  classical
  let _ := (domains h idx).affine
  let _ : IsClosedImmersion (p) := isClosedImmersion_of_comp_eq_id ((P₀₀).family idx).ground _
    ((P₀₀ idx).coordinates.ground_eq ((F).mapsChart i hy))
  let a (w : ℂ) := if H (old y, w) ≫ pr₀ = (p) then H (old y, w)
    else ((F) i).point (c₁ y) ≫ (F).position i
  have ha (w : ℂ) : a w ≫ pr₀ = (p) := by
    unfold a
    split
    · assumption
    rw [Category.assoc,Projection.position_base,((F) i).right _ hy]
    rfl
  let G : ℂ → Surface h (Y) := fun b =>
    ⟨pullback.lift (a b) (𝟙 k₀) (by rw [ha,Category.id_comp]),pullback.lift_snd _ _ _⟩
  refine ⟨G,fun w hw => ?_⟩
  obtain ⟨hd,_,U',hU,u,_,A,f,_,hf,_,he⟩ := hH w hw
  have ht : AnalyticAt ℂ (fun b : ℂ => (old y,b)) w := analyticAt_const.prod analyticAt_id
  have hp : Brody.Plot a w := by
    refine ⟨_,hU,u,_,points_precomp (hf.comp ht) (A.analytic _ he.self_of_nhds.1),?_⟩
    filter_upwards [ht.continuousAt.eventually hd,ht.continuousAt.eventually he] with z hz hz'
    exact hz'.2.trans (ite_eq_left hz.2).symm
  refine ⟨(plot_smooth h _ G (hp.fibre pr₀ (p) ha)).continuousAt,?_⟩
  exact (pullback.lift_fst _ _ _).trans (ite_eq_left hd.self_of_nhds.2)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
