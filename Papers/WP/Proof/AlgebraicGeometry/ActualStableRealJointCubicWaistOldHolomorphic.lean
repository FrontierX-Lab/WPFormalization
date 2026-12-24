import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldAxis

/-! Holomorphicity in the fixed old chart and in its image in the filled uniformization. -/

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
theorem waist_chart_analytic [Smooth (Y).prestable.projection] {w : ℂ}
    (hH : Germ H c (old y, w)) (G : ℂ → Surface h (Y))
    (hG : ∀ᶠ z in 𝓝 w, (G z).point ≫ j₀ = H (old y, z)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω G w := by
  let _ : IsClosedImmersion (p) := isClosedImmersion_of_comp_eq_id ((P₀₀).family idx).ground _
    ((P₀₀ idx).coordinates.ground_eq ((F).mapsChart i hy))
  let _ := analytic_manifold h (Y)
  have hm := (F).mapsChart i hy
  obtain ⟨S⟩ := Drop.disk_system h (Y)
  obtain ⟨k,u,hu,he⟩ := Surface.Variation.cover S (G w)
  have hg := Surface.Variation.genuine hm S k hu
  obtain ⟨ha,hb,hc⟩ := hH.transition hg.self_of_nhds (by
    rw [Surface.Variation.through hm S k hu,he]
    exact hG.self_of_nhds.symm)
  let r := (S.patch k).recover (comparisons h) hm (dimension_succ h) (atlas h)
    (atlas (stable_succ h))
  let b := fun z : ℂ => (r (H (old y, z))).2
  have ht : AnalyticAt ℂ (fun z : ℂ => (old y, z)) w := analyticAt_const.prod analyticAt_id
  have hd : AnalyticAt ℂ b w := analyticAt_snd.comp (ha.comp ht)
  have hu₀ : b w = u := congrArg Prod.snd hb
  let l := diskChart h (Y) (S.disk k)
  have hl : l ∈ maximalAtlas 𝓘(ℂ) ω (Surface h (Y)) := subset_maximalAtlas (in_atlas h _ _)
  have hu₁ : b w ∈ ball 0 (S.disk k).small.r := hu₀.symm ▸ hu
  have hs : b w ∈ l.target := ball_subset_ball (S.disk k).small_lt.le hu₁
  have hd₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω b w := contMDiffAt_iff_contDiffAt.mpr hd.contDiffAt
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hl hs).comp w hd₁).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually hc,hd.continuousAt.eventually
    (isOpen_ball.eventually_mem hu₁),hG] with z hz hz' he'
  apply Surface.ext
  apply (cancel_mono (j₀)).mp
  change (G z).point ≫ j₀ = (parametrization h (S.disk k) (b z)).point ≫ j₀
  rw [he',← Surface.Variation.through hm S k hz']
  have hm' : (r ∘ H) (old y, z) = (old y, b z) := Prod.ext hz.2 rfl
  rw [← hm']
  exact hz.1.symm

include hy in
theorem waist_image_analytic {w : ℂ} (hH : Germ H c (old y, w))
    (f : ℂ → CompleteSurface (markedImage ρ))
    (hf : ∀ᶠ z in 𝓝 w, ∀ v : Surface h₁ (U), f z = e.choose v ↔ H (old y, z) = T v) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f w := by
  let _ := Drop.Genus.old_curve_smooth h hy
  let B := (F).fixed i hy (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth (U).prestable.projection)
  obtain ⟨A,hA,-,-⟩ := Drop.old_equiv h B
  let G := fun z => A (e.choose.symm (f z))
  have hG : ∀ᶠ z in 𝓝 w, (G z).point ≫ j₀ = H (old y, z) := by
    filter_upwards [hf] with z hz
    let v := e.choose.symm (f z)
    have hv : H (old y, z) = T v := (hz v).mp (e.choose.apply_symm_apply _).symm
    change (A v).point ≫ j₀ = _
    rw [hv,hA]
    exact (Category.assoc _ _ _).trans
      ((F).total_fibre i hy v.point v.ground).symm
  have hg := waist_chart_analytic h i hy hH G hG
  apply ((e.choose.contMDiff _).comp w ((A.symm.contMDiff _).comp w hg)).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by simp [G]

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
