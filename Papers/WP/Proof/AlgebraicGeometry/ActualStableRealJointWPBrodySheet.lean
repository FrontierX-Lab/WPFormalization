import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyOne

/-! Read the hyperbolic metric using a local lift of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

theorem sheet_avoids (z : ℂ) (i : Fin n) :
    (sheet hr C z).point ≠ C.prestable.marks i.succ := by
  intro h
  have h' : sheet hr C z = marked h₊ i.succ := Surface.ext h
  rw [← filled_marks hr C] at h'
  exact Sum.inl_ne_inr ((filled hr C).injective h')

theorem sheet_plot {z : ℂ} (hz : z ∈ 𝔻₀) : Plot (fun w => (sheet hr C w).point) z := by
  let y := sheet hr C z
  obtain ⟨D,hD⟩ := Surface.covered h₊ C y
  let f := coordinate h₊ (C := C) D ∘ sheet hr C
  have hf : AnalyticAt ℂ f z := (sheet_regular hr C D hz hD).1
  have hv : f z ∈ ball (0 : ℂ) D.r := (coordinate_spec h₊ D hD).1
  have ha := D.A.analytic _ (D.inside _ (ball_subset_closedBall hv))
  refine ⟨_,D.affine,D.j,fun w => D.localPoint (f w),?_,?_⟩
  · have hc : AnalyticAt ℂ (D.coord ∘ f) z := D.coord_analytic.comp hf
    filter_upwards [hc.continuousAt.eventually ha,hc.eventually_analyticAt] with w hw hw' s
    exact (hw s).comp hw'
  · have ht : sheet hr C z ∈ (diskChart h₊ C D).source := hD
    filter_upwards [(sheet_smooth hr C hz).continuousAt.eventually
      ((diskChart h₊ C D).open_source.eventually_mem ht)] with w hw
    exact (coordinate_spec h₊ D (x := sheet hr C w) hw).2

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
