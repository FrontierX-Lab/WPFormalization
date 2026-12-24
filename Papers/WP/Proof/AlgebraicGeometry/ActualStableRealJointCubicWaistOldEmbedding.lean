import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldImage

/-! Injective moving disc with its two labelled punctures. -/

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
local notation "X" w:max => Projection.total F i (c₁ y) (plane h₁ i e w)

include hy in
theorem waist_disk_embedding {R : ℝ} (hH : ∀ w ∈ closedBall (0 : ℂ) R, Germ H c (old y, w)) :
    ∃ f : ℂ → CompleteSurface (markedImage ρ), InjOn f (closedBall (0 : ℂ) R) ∧
      ∀ w ∈ closedBall (0 : ℂ) R, ContinuousAt f w ∧
        ∀ v : Surface h₁ (U), f w = e.choose v ↔ H (old y, w) = T v := by
  obtain ⟨f,hf⟩ := waist_disk_image h i hy e hH
  refine ⟨f,?_,hf⟩
  intro w hw u hu he
  have hd := e.choose.apply_symm_apply (f u)
  have ha := ((hf w hw).2 _).mp (he.trans hd.symm)
  have hb := ((hf u hu).2 _).mp hd.symm
  have hc : (old y, w) = (old y, u) := by
    exact (hH w hw).2.1.self_of_nhds.symm.trans
      ((congrArg c (ha.trans hb.symm)).trans (hH u hu).2.1.self_of_nhds)
  exact congrArg Prod.snd hc

include hy in
theorem waist_disk_pair (t : Fin n) {R : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) R, Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c R y (z₁ t)) (hb : chartIn h i H c R y (z₀)) :
    (c (z₁ t)).2 ≠ (c (z₀)).2 ∧
    ∃ f : ℂ → CompleteSurface (markedImage ρ), InjOn f (closedBall (0 : ℂ) R) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, ContinuousAt f w) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, f w ∉ range (oldPoint (Δ ρ)) →
        w = (c (z₁ t)).2 ∨ w = (c (z₀)).2) ∧
      ∀ z : ℍ, chartIn h i H c R y (X z) → f (c (X z)).2 = (op ρ) z := by
  obtain ⟨f,hi,hf⟩ := waist_disk_embedding h i hy e (fun w hw => (hH w hw).1)
  have hm (j : Fin (n + 1)) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) :
      f w = markedCentre ρ j ↔ H (old y, w) = (F).total i (c₁ y) (o₁(c₁ y) ≫ mk₁ j) := by
    rw [← e.choose_spec j,(hf w hw).2,waist_total_mark h i hy j]
  have hh (v : Point X₀) (hv : chartIn h i H c R y v) : H (old y, (c v).2) = v := by
    rw [← hv.1,Prod.mk.eta,hv.2.2]
  refine ⟨?_,f,hi,fun w hw => (hf w hw).1,?_,?_⟩
  · have h₀ := (hm 0 (ball_subset_closedBall hb.2.1)).mpr (hh _ hb)
    have h₁' := (hm t.succ (ball_subset_closedBall ha.2.1)).mpr
      ((hh _ ha).trans (Drop.Genus.total_succ h hy t).symm)
    intro he
    rw [he,h₀] at h₁'
    have hu := e.choose.injective (((e.choose_spec 0).trans h₁').trans (e.choose_spec t.succ).symm)
    exact Fin.succ_ne_zero t (Orders.marks_injective (C := U) (congrArg Surface.point hu.symm))
  · intro w hw hn
    have ht : ¬ ∀ j, f w ≠ markedCentre ρ j := mt (ordinary_iff ρ).mpr hn
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    have he := (hm j hw).mp hj
    have ht' : (c (H (old y, w))).2 = w := congrArg Prod.snd (hH w hw).1.2.1.self_of_nhds
    rw [he] at ht'
    cases j using Fin.cases with
    | zero => exact Or.inr ht'.symm
    | succ j =>
      rw [Drop.Genus.total_succ h hy j] at he ht'
      have hej : j = t := Classical.byContradiction fun hn' => (hH w hw).2 j hn' he
      subst j
      exact Or.inl ht'.symm
  intro z hz
  have he := ((hf _ (ball_subset_closedBall hz.2.1)).2 (e.choose.symm ((op ρ) z))).mpr (hh _ hz)
  exact he.trans (e.choose.apply_symm_apply _)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
