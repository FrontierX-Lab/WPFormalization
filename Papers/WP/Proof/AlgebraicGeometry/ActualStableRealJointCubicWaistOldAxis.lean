import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldMarks

/-! One moving disk on the old family contains a fixed-width tube around each short axis. -/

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

local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)

def waistTube (H : E → Point X₀) (c : Point X₀ → E) (t : Fin n) (R ε : ℝ) (y : V) : Prop :=
  ∀ (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
    (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ) (a b : β),
    pslConjugateOrInverse ((P₁).generator 0) a →
    pslConjugateOrInverse ((P₁).generator t.succ) b →
    physicalLength (ρ.val.hom (b * a)) < ε →
    ∀ (ha : 2 < |Matrix.trace (lift ρ (b * a)).val.val|) (s : ℝ),
      ∀ z ∈ ball (hyperbolicAxis (lift ρ (b * a)).val ha s) ε,
        chartIn h i H c R y ((F).total i (c₁ y) (plane h₁ i e z))

theorem waist_old_axis {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) (hH : Germ H c (old x, 0)) (ht : H (old x, 0) = o₀(old x) ≫ mk₀ t)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, waistTube h i H c t R ε y := by
  obtain ⟨δ,hδ,hw⟩ := waist_old_window h i hx t hH ht hR
  refine ⟨δ / 3,by positivity,?_⟩
  filter_upwards [hw] with y hy hs ρ e a b ha hb hl ht' s z hz
  let A := (lift ρ (b * a)).val
  let p := hyperbolicAxis A ht' s
  have h₁' : dist p (A • p) = physicalLength (ρ.val.hom (b * a)) := by
    rw [hyperbolicAxis_displacement]
    unfold physicalLength translationLength
    simp only [A,lift_smul]
  have h₂ := dist_triangle z p (A • z)
  have h₃ := dist_triangle p (A • p) (A • z)
  have h₄ : dist (A • p) (A • z) = dist z p :=
    ((isometry_smul ℍ A).dist_eq _ _).trans (dist_comm p z)
  have h₅ : dist z p < δ / 3 := mem_ball.mp hz
  apply hy hs ρ e a b ha hb z
  change dist z (A • z) < δ
  linarith only [hl,h₁',h₂,h₃,h₄,h₅]

theorem waist_same_disk {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) (hs : Smooth (Y₀(old x)).prestable.projection)
    (hz : (Drop.sectionAt h t).coord i x = 0) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E) (R ε : ℝ), 0 < R ∧ 0 < ε ∧
      Germ H c (old x, 0) ∧ H (old x, 0) = o₀(old x) ≫ mk₀ t ∧
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ ball (0 : ℂ) R, Germ H c (old y, w) ∧
          ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j) ∧
        chartIn h i H c R y (o₀(old y) ≫ mk₀ t) ∧
        chartIn h i H c R y ((F).total i (c₁ y) (o₁(c₁ y) ≫ mk₁ 0)) ∧
        waistTube h i H c t R ε y := by
  obtain ⟨H,c,hH,ht,he⟩ := old_disk_chart h i hx t hs
  obtain ⟨R,hR,hq⟩ := Metric.nhds_basis_ball.mem_iff.mp he
  obtain ⟨ε,hε,ha⟩ := waist_old_axis h i hx t hH ht hR
  have hm := (((F).analytic i) _ hx).continuousAt.tendsto.comp
    (c₁).continuous.continuousAt.tendsto
  refine ⟨H,c,R,ε,hR,hε,hH,ht,?_⟩
  filter_upwards [old_marks_window h i hx t hH ht hz hR,ha,
    hm.eventually (ball_mem_nhds (old x) hR)] with y hy hy' hy''
  refine ⟨fun w hw => hq ?_,hy.1,hy.2,hy'⟩
  rw [mem_ball,Prod.dist_eq]
  exact max_lt (mem_ball.mp hy'') (mem_ball.mp hw)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
