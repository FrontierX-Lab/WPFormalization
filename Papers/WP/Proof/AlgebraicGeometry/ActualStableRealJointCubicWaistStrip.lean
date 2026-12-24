import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSeparation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistExpansion

/-! The unit winding and all fixed-order slope estimates on the actual physical strip. -/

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

set_option maxHeartbeats 3200000 in
-- Simultaneous specialization of the physical moment, axial coordinate, and parabolic winding.
theorem waist_strip_expansion {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) {a₀ : ℝ} (K : Drop.MeasuredCut h t a₀)
    (hz : (Drop.sectionAt h t).coord i x = 0) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E) (r ε C η : ℝ), 0 < r ∧ 0 < ε ∧ 0 < C ∧ 0 < η ∧
      Germ H c (old x, 0) ∧ H (old x, 0) = o₀(old x) ≫ mk₀ t ∧
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
          ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j) ∧
        chartIn h i H c r y (prior y t) ∧ chartIn h i H c r y (fresh y) ∧
        waistTube h i H c t r ε y ∧
        ∀ (_hi : y ∈ Drop.interior h i) (hs' : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
          (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs' ρ) (a b : β),
          pslConjugateOrInverse ((P₁).generator 0) a →
          pslConjugateOrInverse ((P₁).generator t.succ) b →
          ∀ A : SL₂, NormalizesImageAxis ρ.val (b * a) A →
          physicalLength (ρ.val.hom (b * a)) < min ε (η / 4) →
          let L := physicalLength (ρ.val.hom (b * a))
          let f := waistRead h i e c ∘ waistDevelop A
          let U := (c (prior y t)).2
          K.moment i y = L ^ 2 / 2 →
          ∃ (G : ℂ → ℂ) (k : ℤ), (k = 1 ∨ k = -1) ∧
            DifferentiableOn ℂ G (ball 0 (2 * (η / 4))) ∧
            (∀ w ∈ ball (0 : ℂ) (2 * (η / 4)), Complex.exp (G w) = f w - U) ∧
            (∀ w ∈ ball (0 : ℂ) (η / 4), G (w + L) - G w = k * Ω) ∧
            ∀ (N : ℕ) (d : ℝ), L < d → (2 * (N : ℝ) + 1) * d ≤ η / 4 / 2 →
            ∀ w ∈ ball (0 : ℂ) (η / 4 / 2),
              L * ‖deriv G w - k * Ω / L‖ ≤
                16 * C * π ^ 2 * (L / d) ^ N := by
  obtain ⟨H,c,r,ε,C,η,hr,hε,hC,hη,hH,ht,hU⟩ := waist_strip_slopes h i hx t hz
  have hR := K.waist_gap_rate (i := i) (x := x) hx hz hH ht hr
  refine ⟨H,c,r,ε,C,η,hr,hε,hC,hη,hH,ht,?_⟩
  filter_upwards [hU,hR] with y hy hR'
  obtain ⟨hG,hu,hv,hT,hf⟩ := hy
  refine ⟨hG,hu,hv,hT,?_⟩
  intro hi hs' ρ e a b ha hb A hA hL L f U hm
  let l := fun s : ℝ => waistAxis A s
  let V' := (c (fresh y)).2
  have hpos : 0 < L := hA.1
  obtain ⟨hl,hw,he,hf'⟩ := hf hs' ρ e a b ha hb A hA (lt_min_iff.mp hL).1
  have hy' : c₁ y ∈ (Q i).coordinates.domain := hi.1
  have hsize : L * Real.log (4 * r / ‖V' - U‖) ≤ 8 * π ^ 2 := by
    have hz₀ : fresh y = Drop.Genus.spinPosition h (i := i) (c₁ y) :=
      Drop.Genus.total_zero h hy'
    unfold V'
    rw [hz₀]
    exact hR' hi L hpos hm
  have h₀ (w : ℂ) (h : w ∈ ball (0 : ℂ) (2 * (η / 4))) :=
    hf' w ((Complex.abs_im_le_norm w).trans_lt ((mem_ball_zero_iff.mp h).trans
      (by linarith : 2 * (η / 4) < η)))
  have h₁' (s : ℝ) : f s = (c (waistAt y e (l s))).2 := by
    change waistRead h i e c (l s) = _
    rw [waistRead,UpperHalfPlane.ofComplex_apply]
  obtain ⟨G,k,hk,hD,hB,hp,hs'⟩ := waist_marked_expansion h i hy' e t
    (fun u h => hG u (closedBall_subset_closedBall
      (by linarith : r ≤ 2 * r) h)) hu a b ha hb hl hw hpos (lt_min_iff.mp hL).2 he h₁'
    (fun w h => (h₀ w h).2.2.1) (fun w h => ((h₀ w h).2.2.2.2.2 U (Or.inl rfl)).1)
    (fun w h => (h₀ w (ball_subset_ball (by linarith : η / 4 ≤ 2 * (η / 4)) h)).2.2.2.2.1)
    (fun w h => ((h₀ w h).2.2.2.2.2 U (Or.inl rfl)).2)
  refine ⟨G,k,hk,hD,hB,hp,?_⟩
  intro N d hd hd' w hw'
  apply (mul_le_mul_of_nonneg_left (hs' N d hd hd' w hw') hpos.le).trans
  have hg := mul_le_mul_of_nonneg_right hsize
    (by have : 0 < d := hpos.trans hd; positivity : 0 ≤ 2 * C * (L / d) ^ N)
  change L * (2 * (C * Real.log (4 * r / ‖V' - U‖)) * (L / d) ^ N) ≤ _
  linarith only [hg]

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
