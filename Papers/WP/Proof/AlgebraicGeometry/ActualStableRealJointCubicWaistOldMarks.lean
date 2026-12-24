import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLanding

/-! Both colliding markings enter the same chart of the old smooth family. -/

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

theorem old_chart_section {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (hH : Germ H c (old x, 0)) {A : Scheme.{0}} [IsAffine A] (f : A ⟶ X₀)
    {a : V → Point A} (ha : PointLimit a (𝓝 x) (a x)) (he : a x ≫ f = H (old x, 0))
    (hp : ∀ᶠ y in 𝓝 x, (a y ≫ f) ≫ pr₀ = o₀(old y))
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 x, chartIn h i H c R y (a y ≫ f) := by
  have hv := (c₁).continuous.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem hx)
  have hg : ∀ᶠ y in 𝓝 x, (a y ≫ f) ≫ pr₀ ≫ ((P₀₀).family idx).ground = 𝟙 _ := by
    filter_upwards [hv,hp] with y hy hy'
    rw [← Category.assoc,hy']
    exact (P₀₀ idx).coordinates.ground_eq ((F).mapsChart i hy)
  obtain ⟨hc,hc'⟩ := hH.recovers_limit f ha he hg
  have hq := hc.eventually (continuousAt_snd.eventually (isOpen_ball.eventually_mem
    (mem_ball_self hR)))
  filter_upwards [hc',hc.eventually hH.1,hq,hp,hv] with y hj hj' hj₁ hj₂ hy
  refine ⟨(P₀₀ idx).coordinates.injOn hj'.1 ((F).mapsChart i hy) ?_,hj₁,hj⟩
  rw [← hj'.2,hj,hj₂]

theorem old_marks_window {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) (hH : Germ H c (old x, 0)) (ht : H (old x, 0) = o₀(old x) ≫ mk₀ t)
    (hz : (Drop.sectionAt h t).coord i x = 0) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 x, chartIn h i H c R y (o₀(old y) ≫ mk₀ t) ∧
      chartIn h i H c R y ((F).total i (c₁ y) (o₁(c₁ y) ≫ mk₁ 0)) := by
  let _ := (P₀₀ idx).affine
  have hm := (((F).analytic i) _ hx).continuousAt.tendsto.comp
    (c₁).continuous.continuousAt.tendsto
  have hₐ : PointLimit (fun y => o₀(old y)) (𝓝 x) (o₀(old x)) :=
    fun s => (((P₀₀ idx).coordinates.analytic _ ((F).mapsChart i hx)).self_of_nhds s)
      |>.continuousAt.tendsto.comp hm
  have hₛ := old_chart_section h i hx hH (mk₀ t) hₐ ht.symm
    (Eventually.of_forall fun y => by rw [Category.assoc,(G₀).prestable.section_eq,
      Category.comp_id]) hR
  have hb : PointLimit (fun y => ((F) i).point (c₁ y)) (𝓝 x) (((F) i).point (c₁ x)) :=
    fun s => (((F) i).regular _ hx).self_of_nhds s |>.continuousAt.tendsto.comp
      (c₁).continuous.continuousAt.tendsto
  have hd := landing_mark h i hx t (by simpa using hz)
  have hv := (c₁).continuous.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem hx)
  have he : ∀ᶠ y in 𝓝 x, (((F) i).point (c₁ y) ≫ (F).position i) ≫ pr₀ = o₀(old y) := by
    filter_upwards [hv] with y hy
    rw [Category.assoc,Projection.position_base]
    exact ((F) i).right _ hy
  have ht' := old_chart_section h i hx hH ((F).position i) hb (hd.trans ht.symm) he hR
  filter_upwards [hₛ,ht',hv] with y hy hy' hy₀
  rw [Drop.Genus.total_zero h hy₀]
  exact ⟨hy,hy'⟩

attribute [local instance] finiteType

theorem old_disk_chart {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) (hs : Smooth (Y₀(old x)).prestable.projection) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E), Germ H c (old x, 0) ∧
      H (old x, 0) = o₀(old x) ≫ mk₀ t ∧
      ∀ᶠ q in 𝓝 (old x, (0 : ℂ)), Germ H c q ∧ ∀ j, j ≠ t →
        H q ≠ o₀(q.1) ≫ mk₀ j := by
  obtain ⟨S⟩ := Drop.disk_system h (Y₀(old x))
  obtain ⟨l,w,hw,he⟩ := Surface.Variation.cover S (Surface.marked h (C := Y₀(old x)) t)
  have h₃ := ball_subset_ball (S.disk l).small_lt.le hw
  have h₄ : (S.disk l).point w = (Y₀(old x)).prestable.marks t :=
    (param_point h _ h₃).symm.trans (congrArg Surface.point he)
  have h₅ := (S.patch l).isolated w (ball_subset_closedBall h₃) t h₄
  subst w
  have hy := (F).mapsChart i hx
  have hg := Surface.Variation.genuine hy S l hw
  refine ⟨_,_,hg.self_of_nhds,?_,hg.and (eventually_all.mpr ?_)⟩
  · rw [Surface.Variation.through hy S l hw,he]
    exact cartesianMarks_fst _ _ _ (G₀).prestable.section_eq t
  intro j
  by_cases hj : j = t
  · exact Eventually.of_forall fun _ hn => (hn hj).elim
  have hn : (S.disk l).point 0 ≠ (Y₀(old x)).prestable.marks j := by
    intro h'
    exact Set.disjoint_left.mp ((Y₀(old x)).prestable.disjoint hj) (Set.mem_range_self (o))
      ⟨(o),congrArg (fun a => a (o)) (h'.symm.trans h₄).symm⟩
  exact (S.avoids_mark (comparisons h) hy (dimension_succ h) (atlas h) (atlas h₁)
    l (ball_subset_closedBall h₃) j hn).mono fun _ hp _ => hp

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
