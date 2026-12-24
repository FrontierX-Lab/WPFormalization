import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldHolomorphic

/-! Reading the old fibre coordinate directly on the complex upper half plane. -/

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


attribute [local instance] finiteType

include hy in
omit [Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)).prestable.projection] in
theorem waist_surface_read [Smooth (Y).prestable.projection] {w z : ℂ}
    (hH : Germ H c (old y, w)) (G : ℂ → Surface h (Y))
    (hG : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω G z) (he : (G z).point ≫ j₀ = H (old y, w)) :
    AnalyticAt ℂ (fun a => (c ((G a).point ≫ j₀)).2) z := by
  let _ := analytic_manifold h (Y)
  have hm := (F).mapsChart i hy
  obtain ⟨S⟩ := Drop.disk_system h (Y)
  obtain ⟨k,u,hu,he'⟩ := Surface.Variation.cover S (G z)
  have hg := Surface.Variation.genuine hm S k hu
  obtain ⟨ha,-,-⟩ := hg.self_of_nhds.transition hH (by
    rw [Surface.Variation.through hm S k hu,he']
    exact he)
  let l := diskChart h (Y) (S.disk k)
  have hl : l ∈ maximalAtlas 𝓘(ℂ) ω (Surface h (Y)) := subset_maximalAtlas (in_atlas h _ _)
  have hu₀ : u ∈ l.target := ball_subset_ball (S.disk k).small_lt.le hu
  have hs : G z ∈ l.source := he' ▸ l.map_target hu₀
  have hu₁ : l (G z) = u := (congrArg l he').symm.trans (l.right_inv hu₀)
  have hd : AnalyticAt ℂ (l ∘ G) z :=
    ((contMDiffAt_of_mem_maximalAtlas hl hs).comp z hG).contDiffAt.analyticAt
  let b := fun a => (old y, l (G a))
  have hb : AnalyticAt ℂ b z := analyticAt_const.prod hd
  have ha' : b z = (old y, u) := Prod.ext rfl hu₁
  rw [← ha'] at ha
  apply (analyticAt_snd.comp (ha.comp hb)).congr
  filter_upwards [hG.continuousAt.eventually (l.open_source.eventually_mem hs),
    hd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show (l ∘ G) z ∈ ball 0 (S.disk k).small.r by
        rw [Function.comp_apply,hu₁]
        exact hu))] with a ha₁ ha₂
  have he₀ : parametrization h (S.disk k) ((l ∘ G) a) = G a := l.left_inv ha₁
  have he₁ := Surface.Variation.through hm S k ha₂
  rw [he₀] at he₁
  exact congrArg (fun q => (c q).2) he₁

def waistRead (c : Point X₀ → E) (z : ℂ) : ℂ :=
  (c ((F).total i (c₁ y) (plane h₁ i e (UpperHalfPlane.ofComplex z)))).2

include hy in
theorem waist_read_analytic {w z : ℂ} (hz : 0 < z.im) (hH : Germ H c (old y, w))
    (he : (F).total i (c₁ y) (plane h₁ i e (UpperHalfPlane.ofComplex z)) = H (old y, w)) :
    AnalyticAt ℂ (waistRead h i e c) z := by
  let _ := Drop.Genus.old_curve_smooth h hy
  let B := (F).fixed i hy (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth (U).prestable.projection)
  obtain ⟨A,hA,-,-⟩ := Drop.old_equiv h B
  let d := fun a => e.choose.symm ((op ρ) (UpperHalfPlane.ofComplex a))
  let G := A ∘ d
  have hG : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω G z := by
    have h₁' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω UpperHalfPlane.ofComplex z :=
      UpperHalfPlane.contMDiffAt_ofComplex hz
    have h₂ := ((oldPoint_analytic (Δ ρ)).comp (OrbitSurface.analytic_projection (Δ ρ)))
    exact (A.contMDiff _).comp z ((e.choose.symm.contMDiff _).comp z
      ((h₂ _).comp z h₁'))
  have hg (a : ℂ) : (G a).point ≫ j₀ =
      (F).total i (c₁ y) (plane h₁ i e (UpperHalfPlane.ofComplex a)) := by
    rw [show G a = A (d a) from rfl,hA]
    exact (Category.assoc _ _ _).trans
      ((F).total_fibre i hy (d a).point (d a).ground).symm
  have ha := waist_surface_read h i hy hH G hG ((hg z).trans he)
  exact ha.congr (Eventually.of_forall fun a => congrArg (fun q => (c q).2) (hg a))

include hy in
theorem waist_read_chart {R : ℝ} (hH : ∀ w ∈ ball (0 : ℂ) R, Germ H c (old y, w))
    (z : ℍ) (he : chartIn h i H c R y ((F).total i (c₁ y) (plane h₁ i e z))) :
    AnalyticAt ℂ (waistRead h i e c) (z : ℂ) := by
  apply waist_read_analytic h i hy e z.im_pos (hH _ he.2.1)
  rw [UpperHalfPlane.ofComplex_apply,← he.1]
  exact he.2.2.symm

include hy in
theorem waist_read_on {R : ℝ} (hH : ∀ w ∈ ball (0 : ℂ) R, Germ H c (old y, w))
    {D : Set ℍ} (he : ∀ z ∈ D, chartIn h i H c R y ((F).total i (c₁ y) (plane h₁ i e z))) :
    AnalyticOnNhd ℂ (waistRead h i e c) ((fun z : ℍ => (z : ℂ)) '' D) := by
  rintro _ ⟨z,hz,rfl⟩
  exact waist_read_chart h i hy e hH z (he z hz)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
