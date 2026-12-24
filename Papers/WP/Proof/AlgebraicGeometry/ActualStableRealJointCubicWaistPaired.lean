import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormSpeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistDistance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFormula

/-! Write the spin defect using the common two-pole regularization on the actual old disc. -/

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
local notation "fresh" v:max => Projection.total F i (c₁ v) (o₁(c₁ v) ≫ mk₁ 0)
local notation "prior" v:max t:max => o₀(old v) ≫ mk₀ t
local notation "axisAt" ρ:max a:max b:max l:max s:max =>
  hyperbolicAxis (Subtype.val (lift ρ (b * a))) l s
local notation "waistAt" y:max f:max w:max => Projection.total F i (c₁ y) (plane h₁ i f w)

open Surface.Path
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped Real
local notation "Ω" => (2 * (π : ℂ) * Complex.I)


open Drop Drop.Genus Physical Physical.Boundary Physical.Liouville
attribute [local instance] finiteType
local notation "position" => spinPosition h (i := i)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g (n + 1)) v

set_option maxHeartbeats 2500000 in
-- Keep the disk system computing the metric fixed while changing from the marked to the old chart.
theorem waist_paired_form {y : V} (hi : y ∈ interior h i)
    (t : Fin n) {a₀ : ℝ} (K : MeasuredCut h t a₀)
    (hK : ActualReflection h₁ K.J) (hN : GoodPotential h₁ K.N) {r : ℝ}
    (hG : ∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (hU : chartIn h i H c r y (prior y t)) (hB : chartIn h i H c r y (fresh y))
    {u : V} (hu : fderiv ℝ ((F).chartMap i) y u = 0)
    {a : ℂ} (hs : let D := (c (fresh y)).2 - (c (prior y t)).2
                  (fderiv ℂ (c ∘ position) (c₁ y) (c₁ u)).2 = spinRate D + D ^ 2 * a) :
    letI := hi.2.2
    let U := (c (prior y t)).2
    let B := (c (fresh y)).2
    ∃ S : Forget.Fibre.System (Drop.forget h₁) (Y₁(c₁ y)), ∀ v : V,
      ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball (0 : ℂ) r) ∧
        (∀ w ∈ ball (0 : ℂ) r, w ≠ U → w ≠ B →
          f w = (w - B) * (w - U) * spinOldForm h hi.1 S H c (c₁ v) w) ∧
        K.spinGap i y u v = fderiv ℝ (K.moment i) y v -
          2 * ((Ω + (B - U) * a) * Ω * f B).re := by
  let _ := hi.2.2
  intro U B
  obtain ⟨S,hS⟩ := K.spin_gap_residue hK hN i hi
  let k := spinMain h S
  have hk := spin_main_at h S
  have h₁' : H (old y, U) = prior y t := by
    unfold U
    conv_lhs => arg 1; arg 1; rw [← hU.1]
    exact hU.2.2
  have h₂' : H (old y, B) = position (c₁ y) := by
    unfold B
    rw [← hB.1, Prod.mk.eta, hB.2.2]
    exact total_zero h hi.1
  have h₃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :=
    hG w (ball_subset_closedBall (ball_subset_ball (by
      linarith [pos_of_mem_ball hw] : r ≤ 2 * r) hw))
  have he : spinImage h hi.1 S k (c₁ y, 0) = H (old y, B) :=
    (spin_image_mark h hi.1 S k 0 hk).trans ((total_zero h hi.1).trans h₂'.symm)
  refine ⟨S,fun v => ?_⟩
  obtain ⟨f,hf,hf',hz⟩ := spin_old_extension h hi.1 S k hk t h₃ hU.2.1 hB.2.1 h₁' h₂' (c₁ v)
  refine ⟨f,hf,hf',?_⟩
  have hp := spin_old_pairing h hi.1 S k hk (MeasuredCut.spin_vertical_complex i hi u hu)
    (h₃ B hB.2.1).1 he hs (c₁ v) hz
  rw [hS u hu v,hp,neg_mul,← sub_eq_add_neg]

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
