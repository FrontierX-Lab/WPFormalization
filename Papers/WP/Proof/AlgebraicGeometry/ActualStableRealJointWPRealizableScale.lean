import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableImages

/-! A uniform disk at any point of the upper half plane with a continuous local inverse. -/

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

open WP.Geometry.HyperbolicBoundary Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
local notation "i₀" => UpperHalfPlane.I
open IsManifold

def recenter (z : ℍ) (w : ℂ) := diskLift z.toSL2R (w/2)
def reduce (z t : ℍ) := 2 * diskRead z.toSL2R⁻¹ t

theorem recenter_zero (z : ℍ) : recenter z 0 = z := by
  have h : cayley i₀ = 0 := by simp [cayley]
  unfold recenter diskLift
  rw [zero_div,← h,disk_source,UpperHalfPlane.toSL2R_smul_I]

theorem recenter_reduce (z t : ℍ) : recenter z (reduce z t) = t := by
  unfold recenter reduce
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  simpa only [inv_inv] using diskLift_read z.toSL2R⁻¹ t

theorem recenter_regular (z : ℍ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (recenter z) w := by
  have hv : w/2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [mem_ball_zero_iff.mp hw]
  have hf : ContDiffAt ℂ ∞ (fun w : ℂ => w / 2) w := by fun_prop
  exact (diskLift_smooth z.toSL2R hv).comp w hf.contMDiffAt

theorem reduce_limit {I : Type} {l : Filter I} {z t : I → ℍ}
    (h : Tendsto (fun j => dist (z j) (t j)) l (𝓝 0)) :
    Tendsto (fun j => reduce (z j) (t j)) l (𝓝 0) := by
  have hs : Tendsto (fun j => (z j).toSL2R⁻¹ • t j) l (𝓝 i₀) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    convert h using 1
    funext j
    rw [← (isometry_smul ℍ (z j).toSL2R).dist_eq,
      smul_inv_smul,UpperHalfPlane.toSL2R_smul_I,dist_comm]
  have ht := (diskRead_smooth 1 i₀).continuousAt.tendsto.comp hs
  simp only [Function.comp_def,diskRead,one_smul] at ht
  rw [show cayley i₀ = 0 by simp [cayley]] at ht
  simpa only [reduce,diskRead,mul_zero] using ht.const_mul (2 : ℂ)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
