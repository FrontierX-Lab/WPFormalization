import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistEscape
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopStrip

/-! Escape points in every horizontal period of the actual waist chart. -/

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

open Surface.Path
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

include hy in
theorem waist_strip_witness (t : Fin n) {r η : ℝ}
    (hG : ∀ z ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, z) ∧
      ∀ j, j ≠ t → H (old y, z) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c r y (z₁ t)) (hb : chartIn h i H c r y (z₀))
    (d : β) (A : SL₂) (hA : NormalizesImageAxis ρ.val d A)
    (hstrip : ∀ z : ℂ, |z.im| < η →
      0 < (waistExp z).im ∧ chartIn h i H c r y (X(waistAxis A z)))
    {w : ℂ} (hw : |w.im| < η) :
    let f := waistRead h i e c ∘ waistDevelop A
    ∃ s ∈ Icc (0 : ℝ) (physicalLength (ρ.val.hom d)),
      ‖(c (z₀)).2 - (c (z₁ t)).2‖ / 2 < ‖f (w + s) - (c (z₁ t)).2‖ := by
  intro f
  let L := physicalLength (ρ.val.hom d)
  have hL : 0 < L := hA.1
  let σ := fun s : ℝ => min (max s 0) 1 * L
  have hσ (s : ℝ) : σ s ∈ Icc (0 : ℝ) L :=
    ⟨mul_nonneg (le_min (le_max_right ..) zero_le_one) hL.le,
      mul_le_of_le_one_left hL.le (min_le_right ..)⟩
  have h₀ : σ 0 = 0 := by simp [σ]
  have hend : σ 1 = L := by simp [σ]
  let a := fun s : ℝ => w + (σ s : ℂ)
  have hc : Continuous a := by unfold a σ; fun_prop
  have hv (s : ℝ) := hstrip (a s) (by simpa [a] using hw)
  let l := fun s => waistAxis A (a s)
  let b := fun s => f (a s)
  have hl : Continuous l := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (waist_develop_analytic A (hv s).1).continuousAt.comp (f := a) hc.continuousAt
  have hr : 0 < r := pos_of_mem_ball ha.2.1
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : Germ H c (old y, z) :=
    (hG z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))).1
  have hb' : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hf : AnalyticAt ℂ (waistRead h i e c) (waistDevelop A (a s)) :=
      waist_read_chart h i hy e hg _ (hv s).2
    exact (hf.comp (waist_develop_analytic A (hv s).1)).continuousAt.comp (f := a) hc.continuousAt
  have he : l 1 = (lift ρ d).val • l 0 := by
    simp only [l,a,hend,h₀,Complex.ofReal_zero,add_zero]
    exact waist_axis_deck h ρ d A hA (hstrip w hw).1
  have hx : b 0 = b 1 := by
    simp only [b,a,hend,h₀,Complex.ofReal_zero,add_zero]
    exact (waist_develop_period h i e c d A hA (hstrip w hw).1).symm
  have he' (s : ℝ) : b s = (c (X(l s))).2 := by
    simp only [b,f,l,Function.comp_apply,waistRead,waistDevelop,UpperHalfPlane.ofComplex_apply]
  obtain ⟨s,hs⟩ := waist_disk_path h i hy e t hG ha hb (lift ρ d)
    (realize_length h ρ d hA.1).1 l hl he b hb' hx (fun s => (hv s).2) he'
  exact ⟨σ s,hσ s,hs⟩

include hy in
theorem waist_strip_witness_ball (t : Fin n) {r η : ℝ}
    (hG : ∀ z ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, z) ∧
      ∀ j, j ≠ t → H (old y, z) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c r y (z₁ t)) (hb : chartIn h i H c r y (z₀))
    (d : β) (A : SL₂) (hA : NormalizesImageAxis ρ.val d A)
    (hstrip : ∀ z : ℂ, |z.im| < η →
      0 < (waistExp z).im ∧ chartIn h i H c r y (X(waistAxis A z)))
    {w : ℂ} (hw : |w.im| < η)
    {δ : ℝ} (hδ : physicalLength (ρ.val.hom d) < δ) :
    let f := waistRead h i e c ∘ waistDevelop A
    ∃ z ∈ ball w δ, z.im = w.im ∧
      ‖(c (z₀)).2 - (c (z₁ t)).2‖ / 2 < ‖f z - (c (z₁ t)).2‖ := by
  intro f
  obtain ⟨s,hs,hb'⟩ := waist_strip_witness h i hy e t hG ha hb d A hA hstrip hw
  refine ⟨w + s,?_,by simp,hb'⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs.1]
  exact hs.2.trans_lt hδ

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
