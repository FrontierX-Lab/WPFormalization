import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistDominance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistWitness

/-! An exponential separation estimate uniformly along the shorter physical waist periods. -/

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

set_option maxHeartbeats 3400000 in
-- The same disc, constants, and physical marking product are used for both period estimates.
theorem waist_strip_distance {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) {a₀ : ℝ} (K : Drop.MeasuredCut h t a₀)
    (hz : (Drop.sectionAt h t).coord i x = 0) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E) (r ε C η κ δ : ℝ),
      0 < r ∧ 0 < ε ∧ 0 < C ∧ 0 < η ∧ 0 < κ ∧ 0 < δ ∧ δ ≤ κ / 2 ∧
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
          physicalLength (ρ.val.hom (b * a)) < δ →
          let L := physicalLength (ρ.val.hom (b * a))
          let f := waistRead h i e c ∘ waistDevelop A
          let U := (c (prior y t)).2
          let B := (c (fresh y)).2
          K.moment i y = L ^ 2 / 2 →
          ∃ (G : ℂ → ℂ) (k : ℤ), (k = 1 ∨ k = -1) ∧
            DifferentiableOn ℂ G (ball 0 (2 * (η / 4))) ∧
            (∀ w ∈ ball (0 : ℂ) (2 * (η / 4)), Complex.exp (G w) = f w - U) ∧
            (∀ w ∈ ball (0 : ℂ) (η / 4), G (w + L) - G w = k * Ω) ∧
            (∀ z ∈ ball (0 : ℂ) κ,
              ‖B - U‖ < ‖f z - U‖ ∧
                ‖B - U‖ / 2 * Real.exp (8 * κ / L) < ‖f z - U‖) ∧
            ∀ (N : ℕ) (d : ℝ), L < d → (2 * (N : ℝ) + 1) * d ≤ η / 4 / 2 →
            ∀ w ∈ ball (0 : ℂ) (η / 4 / 2),
              L * ‖deriv G w - k * Ω / L‖ ≤
                16 * C * π ^ 2 * (L / d) ^ N := by
  obtain ⟨H,c,r,ε,C,η,hr,hε,hC,hη,hH,ht,hU⟩ := waist_strip_expansion h i hx t K hz
  obtain ⟨η',hη',hδ⟩ := waist_axis_radius h hε
  let R := min (η / 4 / 2) η'
  let d := R / 4
  let δ := min (min ε (R / 8 / 2)) (d / (16 * C * π ^ 2))
  have hR : 0 < R := lt_min (by positivity) hη'
  have hr₀ : R ≤ η / 4 / 2 := min_le_left _ _
  have hp : 0 < d := by unfold d; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ R / 8 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨H,c,r,ε,C,η,R / 8,δ,hr,hε,hC,hη,by positivity,hd,hl,hH,ht,?_⟩
  filter_upwards [hU] with y hy
  obtain ⟨hG,hu,hv,hT,hf⟩ := hy
  refine ⟨hG,hu,hv,hT,?_⟩
  intro hi hs' ρ e a b ha hb A hA hL L f U B hm
  have hpos : 0 < L := hA.1
  have hsmall : L < min ε (R / 8 / 2) := (lt_min_iff.mp hL).1
  have hε' := (lt_min_iff.mp hsmall).1
  have h₀ : L < d := by unfold d; linarith [(lt_min_iff.mp hsmall).2]
  obtain ⟨G,k,hk,hg,he,hw,hb'⟩ := hf hi hs' ρ e a b ha hb A hA
    (lt_min hε' (by change L < η / 4; unfold d at h₀; linarith)) hm
  have ht' : ball (0 : ℂ) R ⊆ ball (0 : ℂ) (2 * (η / 4)) :=
    ball_subset_ball (by linarith)
  have hd' : ∀ z ∈ ball (0 : ℂ) R, L * ‖deriv G z - k * Ω / L‖ ≤ 1 := by
    intro z hz'
    have h₂ := hb' 1 d h₀ (by push_cast; unfold d; linarith) z (ball_subset_ball hr₀ hz')
    apply h₂.trans
    rw [pow_one,← mul_div_assoc,div_le_one hp]
    exact ((lt_div_iff₀' (by positivity : 0 < 16 * C * π ^ 2)).mp
      (lt_min_iff.mp hL).2).le
  have hA' := (realize_length h ρ (b * a) hA.1).1
  obtain ⟨s,hS⟩ := hδ ρ (b * a) A hA hA'
  have hchart (w : ℂ) (hw' : |w.im| < η') :
      0 < (waistExp w).im ∧ chartIn h i H c r y (waistAt y e (waistAxis A w)) :=
    ⟨(hS w hw').1,hT hs' ρ e a b ha hb hε' hA' _ _ (hS w hw').2.2⟩
  have h₁' (w : ℂ) (hw' : w ∈ ball (0 : ℂ) R) :
      ∃ u ∈ Icc (0 : ℝ) L, ‖B - U‖ / 2 < ‖Complex.exp (G (w + u))‖ := by
    have him := ((Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.mp hw')).trans_le
      (show R ≤ η' from min_le_right _ _)
    obtain ⟨u,hu',he'⟩ := waist_strip_witness h i hi.1 e t hG hu hv (b * a) A hA hchart him
    have hz' : w + (u : ℂ) ∈ ball 0 (2 * (η / 4)) :=
      waist_segment (by positivity) hpos (by unfold d at h₀; linarith : L < η / 4)
        (ball_subset_ball (by linarith : R ≤ η / 4) hw')
        (by rwa [uIcc_of_le hpos.le])
    exact ⟨u,hu',by rw [he _ hz']; exact he'⟩
  refine ⟨G,k,hk,hg,he,hw,fun z hz' => ?_,hb'⟩
  rw [show 8 * (R / 8) = R by ring,← he _ (ht' (ball_subset_ball (by linarith) hz'))]
  exact waist_dominance hR hpos h₀ hk (hg.mono ht') hd' h₁' hz'

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
