import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableRim

/-! Uniformity of point evaluation in the affine and complex manifold structures. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0



open Metric IsManifold Brody
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
  [Smooth C.prestable.projection]

theorem surface_limit (x : Surface h C) {Y : Scheme.{0}} (j : C.prestable.curve ⟶ Y) :
    Converges (fun y : Surface h C => y.point ≫ j) (𝓝 x) (x.point ≫ j) := by
  obtain ⟨D,hD⟩ := Surface.covered h C x
  let f := coordinate h (C := C) D
  have hf : ContinuousAt f x := (diskChart h C D).continuousAt hD
  have hv : f x ∈ ball (0 : ℂ) D.r := (coordinate_spec h D hD).1
  have ha := D.A.analytic _ (D.inside _ (ball_subset_closedBall hv))
  refine ⟨_,D.affine,D.j ≫ j,fun z => D.localPoint (f z),D.localPoint (f x),?_,?_,?_⟩
  · intro s
    exact ((ha.self_of_nhds s).continuousAt.tendsto.comp
      (D.coord_analytic.continuousAt.tendsto.comp hf.tendsto))
  · rw [← Category.assoc]
    exact congrArg (fun p => p ≫ j) (coordinate_spec h D hD).2
  · filter_upwards [(diskChart h C D).open_source.eventually_mem hD] with w hw
    rw [← Category.assoc]
    exact congrArg (fun p => p ≫ j) (coordinate_spec h D (x := w) hw).2

theorem surface_plot {F : ℂ → Surface h C} {z : ℂ}
    (hs : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F w) :
    Plot (fun w => (F w).point) z := by
  obtain ⟨D,hD⟩ := Surface.covered h C (F z)
  let e := diskChart h C D
  let f := coordinate h (C := C) D ∘ F
  have he : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h C) := subset_maximalAtlas (in_atlas h C D)
  have ht := hs.self_of_nhds.continuousAt.eventually (e.open_source.eventually_mem hD)
  have hf : AnalyticAt ℂ f z := by
    refine DifferentiableOn.analyticAt (s := {w | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F w ∧ F w ∈ e.source})
      (fun v hv => ?_) (hs.and ht)
    have hm := (contMDiffAt_of_mem_maximalAtlas he hv.2).comp v hv.1
    exact ((contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by simp)).differentiableWithinAt
  have hv : f z ∈ ball (0 : ℂ) D.r := (coordinate_spec h D hD).1
  have ha := D.A.analytic _ (D.inside _ (ball_subset_closedBall hv))
  refine ⟨_,D.affine,D.j,fun w => D.localPoint (f w),?_,?_⟩
  · have hc : AnalyticAt ℂ (D.coord ∘ f) z := D.coord_analytic.comp hf
    filter_upwards [hc.continuousAt.eventually ha,hc.eventually_analyticAt] with w hw hw' s
    exact (hw s).comp hw'
  · exact ht.mono fun _ hw => (coordinate_spec h D hw).2

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
