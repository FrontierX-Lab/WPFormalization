import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableScale

/-! Disks and ordinary values over the same framed chart. -/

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


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)
variable {y : RealModel (WP.dimension g n)}
    {r : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) y)).prestable.projection]
    (e : UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) y)) r)

open WP.Geometry.HyperbolicBoundary Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
local notation "i₀" => UpperHalfPlane.I
open IsManifold

theorem plane_plot (a : ℍ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    Plot (fun z => plane h i e (recenter a z)) w := by
  let p := oldPoint (Δ r) ∘ OrbitSurface.projection (Δ r)
  let f := e.choose.symm ∘ p ∘ recenter a
  refine (surface_plot h (F := f) (z := w) ?_).post (pullback.fst pr (v₀ y))
  filter_upwards [isOpen_ball.eventually_mem
    (closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hw)] with z hz
  exact ((e.choose.symm.contMDiff _).of_le (by simp)).comp z
    ((((oldPoint_analytic (Δ r)).comp (OrbitSurface.analytic_projection (Δ r))) _).of_le
      (by simp) |>.comp z (recenter_regular a hz))

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

include hx hu

theorem near_base : PointLimit (fun j => v₀(u j)) L (v₀ x) :=
  fun q => (((domains h i).coordinates.analytic _ hx).self_of_nhds q).continuousAt.tendsto.comp
    ((c₀).continuous.continuousAt.tendsto.comp hu)

theorem near_ground : ∀ᶠ j in L, v₀(u j) ≫ κ₀ = 𝟙 _ := by
  have hu' := (c₀).continuous.continuousAt.tendsto.comp hu
  exact (hu'.eventually ((domains h i).coordinates.isOpen.eventually_mem hx)).mono
    fun _ hj => (domains h i).coordinates.ground_eq hj

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
