import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldAvoid

/-! The physical waist winds once in its actual old marked chart. -/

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
    [Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)).prestable.projection]
local notation "Y" => Y₀(old y)
local notation "U" => Y₁(c₁ y)
local notation "p" => o₀(old y)
local notation "j₀" => pullback.fst pr₀ (p)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst pr₁ (o₁(c₁ y))
local notation "T" u:max => Projection.total F i (c₁ y) (Surface.point u ≫ j₁)
local notation "z₀" => Projection.total F i (c₁ y) (o₁(c₁ y) ≫ mk₁ 0)
local notation "z₁" t:max => o₀(old y) ≫ mk₀ t
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (e : UniformizedBy (stable_succ h)
      ((domains (stable_succ h)).curve i (complexify (WP.dimension g (n + 1)) y)) ρ)
local notation "X" w:max => Projection.total F i (c₁ y) (plane h₁ i e w)
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "Xc" u:max => Prod.snd (c (X u))
local notation "axisAt" a:max b:max l:max =>
  hyperbolicAxis (Subtype.val (lift ρ (b * a))) l
local notation "periodOf" a:max b:max => physicalLength (ρ.val.hom (b * a))

include hy in
theorem waist_axis_winding (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) r, Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (hm : chartIn h i H c r y (z₁ t)) (hn : chartIn h i H c r y (z₀)) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (hd : 2 < |Matrix.trace (lift ρ (b * a)).val.val|)
    (hw : ∀ s, chartIn h i H c r y (X((axisAt a b hd) s))) :
    ∃ (D : ℝ → ℂ) (k : ℤ), (k = 1 ∨ k = -1) ∧ Continuous D ∧
      (∀ s, Complex.exp (D s) = Xc((axisAt a b hd) s) - (c (z₁ t)).2) ∧
      ∀ s, D (s + periodOf a b) = D s + (k : ℂ) * Ω := by
  let d := lift ρ (b * a)
  let A := axisAt a b hd
  let m := periodOf a b
  let q (s : ℝ) := Xc(A s) - (c (z₁ t)).2
  have hm' : m = translationLength d.val := by
    simp only [m,d,physicalLength,translationLength,lift_smul]
  have hs (s : ℝ) : A (s + m) = d.val • A s := by
    rw [hm']
    exact (hyperbolicAxis_translates _ hd s).symm
  have hp : Function.Periodic q m := by
    intro s
    unfold q
    rw [hs]
    exact congrArg (fun u => (c ((F).total i (c₁ y)
      ((e.choose.symm (oldPoint (Δ ρ) u)).point ≫ j₁))).2 - (c (z₁ t)).2)
      (OrbitSurface.projection_smul (Δ ρ) d (A s))
  have hA : Continuous A := (isometry_hyperbolicAxis _ _).continuous
  have hq : Continuous q := by
    have hC : Continuous (fun s => waistRead h i e c (A s)) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      have ht := waist_read_chart h i hy e
        (fun w hw => (hH w (ball_subset_closedBall hw)).1) (A s) (hw s)
      exact ht.continuousAt.comp (f := fun q => (A q : ℂ))
        (UpperHalfPlane.continuous_coe.comp hA).continuousAt
    simp only [waistRead,UpperHalfPlane.ofComplex_apply] at hC
    exact hC.sub continuous_const
  have hq' (s : ℝ) : q s ≠ 0 :=
    sub_ne_zero.mpr (waist_disk_avoid h i hy e t hm hn (hw s)).1
  obtain ⟨D,k,hD,hE,hP⟩ := Drop.Cycles.periodic_log hq hq' hp
  refine ⟨D,k,?_,hD,hE,hP⟩
  refine waist_log_degree h i hy e t hH hm a b ha hb hA hw hD hE ?_ (hP 0)
  exact (hs 0).trans (lift_smul ρ (b * a) _)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
