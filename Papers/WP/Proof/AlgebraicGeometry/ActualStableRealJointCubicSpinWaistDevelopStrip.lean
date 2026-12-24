import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopAxis

/-! Read the actual old marked coordinates on a uniform holomorphic waist strip. -/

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

theorem waist_axis_real (A : SL₂) (s : ℝ) : waistAxis A s = A • axis s := by
  have h₀ : UpperHalfPlane.I = Axial.axis 0 := by apply UpperHalfPlane.ext_re_im <;> simp
  rw [waistAxis,waist_exp_real,Surface.Path.waistPoint,UpperHalfPlane.ofComplex_apply,
    h₀,diagonal_axis,
    zero_add]

theorem waist_axis_continuous (A : SL₂) : Continuous (fun s : ℝ => waistAxis A s) := by
  simp_rw [waist_axis_real]
  exact (isometry_conjugateAxis A).continuous

set_option maxHeartbeats 2800000 in
-- The chart and all estimates are uniform in the chart point, word and choice of axial frame.
theorem waist_strip_slopes {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i x = 0) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E) (r ε C η : ℝ), 0 < r ∧ 0 < ε ∧ 0 < C ∧ 0 < η ∧
      Germ H c (old x, 0) ∧ H (old x, 0) = o₀(old x) ≫ mk₀ t ∧
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
          ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j) ∧
        chartIn h i H c r y (prior y t) ∧ chartIn h i H c r y (fresh y) ∧
        waistTube h i H c t r ε y ∧
        ∀ (hs' : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
          (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs' ρ) (a b : β),
          pslConjugateOrInverse ((P₁).generator 0) a →
          pslConjugateOrInverse ((P₁).generator t.succ) b →
          ∀ A : SL₂, NormalizesImageAxis ρ.val (b * a) A →
          physicalLength (ρ.val.hom (b * a)) < ε →
          let L := physicalLength (ρ.val.hom (b * a))
          let l := fun s : ℝ => waistAxis A s
          let f := waistRead h i e c ∘ waistDevelop A
          let U := (c (prior y t)).2
          let V' := (c (fresh y)).2
          Continuous l ∧ (∀ s, chartIn h i H c r y (waistAt y e (l s))) ∧
          l L = ρ.val.hom (b * a) • l 0 ∧
          ∀ w : ℂ, |w.im| < η → 0 < (waistExp w).im ∧
            chartIn h i H c r y (waistAt y e (waistAxis A w)) ∧
            AnalyticAt ℂ f w ∧ deriv f w ≠ 0 ∧ f (w + L) = f w ∧
            ∀ q : ℂ, q = U ∨ q = V' → f w ≠ q ∧
              ‖deriv f w / (f w - q)‖ ≤ C * Real.log (4 * r / ‖V' - U‖) := by
  obtain ⟨H,c,r,ε,C,hr,hε,hC,hH,h₀,hU⟩ := waist_axis_slopes h i hx t hz
  obtain ⟨η,hη,hδ⟩ := waist_axis_radius h hε
  refine ⟨H,c,r,ε,2 * C,η,hr,hε,by positivity,hη,hH,h₀,?_⟩
  filter_upwards [hU,(c₁).continuous.continuousAt.eventually
    ((Q i).coordinates.isOpen.eventually_mem hx)] with y hy hy'
  obtain ⟨hG,hu,hv,hT,hB⟩ := hy
  refine ⟨hG,hu,hv,hT,?_⟩
  intro hs' ρ e a b ha hb A hA hL L l f U V'
  let _ := hs'
  have hd := (realize_length h ρ (b * a) hA.1).1
  obtain ⟨s,hS⟩ := hδ ρ (b * a) A hA hd
  have hg (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : Germ H c (old y, w) :=
    (hG w (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).1
  have hD : ∀ w : ℂ, |w.im| < η →
      chartIn h i H c r y (waistAt y e (waistAxis A w)) := fun w hw =>
    hT hs' ρ e a b ha hb hL hd _ _ (hS w hw).2.2
  refine ⟨waist_axis_continuous A,fun u => hD u (by simpa using hη),?_,?_⟩
  · have he := waist_axis_deck h ρ (b * a) A hA
      (hS 0 (by simpa using hη)).1
    rw [zero_add,lift_smul] at he
    simpa only [l,L,Complex.ofReal_zero] using he
  intro w hw
  obtain ⟨hpos,h₂,h₃⟩ := hS w hw
  have hnear : ∀ᶠ z in 𝓝 (waistAxis A w), chartIn h i H c r y (waistAt y e z) :=
    (isOpen_ball.eventually_mem h₃).mono fun z hz' => hT hs' ρ e a b ha hb hL hd _ z hz'
  have hf : AnalyticAt ℂ (waistRead h i e c) (waistDevelop A w) :=
    waist_read_chart h i hy' e hg _ (hD w hw)
  have hdev := waist_develop_analytic A hpos
  have hn : deriv f w ≠ 0 := by
    unfold f
    rw [deriv_comp _ hf.differentiableAt hdev.differentiableAt]
    exact mul_ne_zero (waist_read_nonzero h i hy' e hg _ hnear)
      (waist_develop_derivative A hpos h₂).1
  refine ⟨hpos,hD w hw,hf.comp hdev,hn,waist_develop_period h i e c _ A hA hpos,?_⟩
  intro q hq
  refine ⟨?_,?_⟩
  · change waistRead h i e c (↑(waistAxis A w) : ℂ) ≠ q
    rw [waistRead,UpperHalfPlane.ofComplex_apply]
    have ho := waist_disk_avoid h i hy' e t hu hv (hD w hw)
    rcases hq with rfl|rfl
    · exact ho.1
    exact ho.2
  rw [mul_assoc]
  exact waist_develop_slope A hpos h₂ hf q (hB hs' ρ e a b ha hb hd _ hL _ h₃ q hq)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
