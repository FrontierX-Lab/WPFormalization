import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSegment

/-! The logarithmic derivative has signed unit leading coefficient on the physical tube. -/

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
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)
local notation "Xc" u:max => Prod.snd (c (X u))

set_option maxHeartbeats 1250000 in
-- Use the lifted path of the actual marking product to determine the integer.
include hy in
theorem waist_marked_expansion (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) r, Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (hm : chartIn h i H c r y (z₁ t)) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    {l : ℝ → ℍ} (hl : Continuous l)
    (hw : ∀ s, chartIn h i H c r y (X(l s)))
    {L R Cmax : ℝ} (hL : 0 < L) (hs : L < R)
    (he : l L = ρ.val.hom (b * a) • l 0)
    {f : ℂ → ℂ}
    (hf : ∀ s : ℝ, f s = Xc(l s))
    (hu : AnalyticOnNhd ℂ f (ball 0 (2 * R)))
    (hn : ∀ w ∈ ball (0 : ℂ) (2 * R), f w ≠ (c (z₁ t)).2)
    (hp : ∀ w ∈ ball (0 : ℂ) R, f (w + L) = f w)
    (hM : ∀ w ∈ ball (0 : ℂ) (2 * R), ‖deriv f w / (f w - (c (z₁ t)).2)‖ ≤ Cmax) :
    ∃ (G : ℂ → ℂ) (k : ℤ), (k = 1 ∨ k = -1) ∧
      DifferentiableOn ℂ G (ball 0 (2 * R)) ∧
      (∀ w ∈ ball (0 : ℂ) (2 * R), Complex.exp (G w) = f w - (c (z₁ t)).2) ∧
      (∀ w ∈ ball (0 : ℂ) R, G (w + L) - G w = k * Ω) ∧
      ∀ (n : ℕ) (d : ℝ), L < d → (2 * (n : ℝ) + 1) * d ≤ R / 2 →
        ∀ w ∈ ball (0 : ℂ) (R / 2),
          ‖deriv G w - k * Ω / L‖ ≤ 2 * Cmax * (L / d) ^ n := by
  let f₀ := fun w => f w - (c (z₁ t)).2
  have hR := hL.trans hs
  have ha' : AnalyticOnNhd ℂ f₀ (ball 0 (2 * R)) :=
    fun z hz => (hu z hz).sub analyticAt_const
  have hm' : ∀ z ∈ ball (0 : ℂ) (2 * R), ‖deriv f₀ z / f₀ z‖ ≤ Cmax := by
    intro z hz
    unfold f₀
    rw [deriv_sub_const]
    exact hM z hz
  obtain ⟨G,k,hG,hg,hk,hd⟩ := waist_log_remainder hR hL hs ha'
    (fun z hz => sub_ne_zero.mpr (hn z hz))
    (fun z hz => congrArg (· - (c (z₁ t)).2) (hp z hz)) hm'
  have h₀ := mem_ball_self (x := (0 : ℂ)) hR
  have hc : MapsTo ((↑) : ℝ → ℂ) (Icc 0 L) (ball 0 (2 * R)) := by
    intro s hs'
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hs'.1]
    linarith [hs'.2]
  have h₁' := waist_degree_segment h i hy e t hH hm a b ha hb hL hl.continuousOn
    (fun s _ => hw s) (hG.comp Complex.continuous_ofReal.continuousOn hc)
    (fun s hs' => (hg _ (hc hs')).trans (congrArg (· - (c (z₁ t)).2) (hf s))) he
    (k := k) (by simpa using hk 0 h₀)
  have hx := fun w hw' => waist_log_lift isOpen_ball ha'.differentiableOn hG hg
    (show w ∈ ball (0 : ℂ) (2 * R) from hw')
  refine ⟨G,k,h₁',fun w hw' => (hx w hw').differentiableAt.differentiableWithinAt,
    hg,hk,?_⟩
  intro n d hv hv' w hw'
  rw [(hx w (ball_subset_ball (by linarith : R / 2 ≤ 2 * R) hw')).deriv]
  exact hd n d hv hv' w hw'

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
