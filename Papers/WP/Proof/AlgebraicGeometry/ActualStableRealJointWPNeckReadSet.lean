import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRestoreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts

/-! Conformal half-plane disks with compact closure for the inverse lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

def readSet (r : ℝ) : Set ℍ := {z | ‖diskRead 1 z‖ < r}

def radialHalf (r : ℝ) (z : ℍ) := diskLift 1 (r • diskRead 1 z)

theorem radialHalf_smooth {r : ℝ} {z : ℍ} (hz : ‖r • diskRead 1 z‖ < 1) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (radialHalf r) z := by
  have hv : ContDiff ℂ ∞ (fun w : ℂ => (r:ℂ)*w) := contDiff_const.mul contDiff_id
  have hu := hv.contMDiff.contMDiffAt.comp z (diskRead_smooth 1 z)
  simp only [← Complex.real_smul] at hu
  exact (diskLift_smooth 1 (mem_ball_zero_iff.mpr hz)).comp z hu

theorem radialHalf_inside {r : ℝ} (hr : r ∈ Ioo 0 1) (z : ℍ) :
    ‖r • diskRead 1 z‖ < r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.mp (diskRead_mem 1 z))

theorem radialHalf_inverse {r : ℝ} (hr : r ∈ Ioo 0 1) {z : ℍ} (hz : z ∈ readSet r) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (radialHalf r⁻¹) z ∧ radialHalf r (radialHalf r⁻¹ z) = z := by
  have ht : ‖r⁻¹ • diskRead 1 z‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr.1),inv_mul_lt_iff₀ hr.1,mul_one]
    exact hz
  refine ⟨radialHalf_smooth ht,?_⟩
  have he := diskRead_lift 1 (mem_ball_zero_iff.mpr ht)
  have he' := diskLift_read 1 z
  rw [inv_one] at he he'
  rw [radialHalf,radialHalf,he,smul_inv_smul₀ hr.1.ne',he']

theorem radialHalf_range {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Set.range (radialHalf r) = readSet r := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    have he := diskRead_lift 1 (mem_ball_zero_iff.mpr ((radialHalf_inside hr w).trans hr.2))
    rw [inv_one] at he
    change ‖diskRead 1 (diskLift 1 _)‖ < _
    rw [he]
    exact radialHalf_inside hr w
  exact fun hz => ⟨_,(radialHalf_inverse hr hz).2⟩

theorem readSet_connected {r : ℝ} (hr : r ∈ Ioo 0 1) :
    IsPreconnected (readSet r) := by
  rw [← radialHalf_range hr]
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (radialHalf r) :=
    fun z => radialHalf_smooth ((radialHalf_inside hr z).trans hr.2)
  exact isPreconnected_range hh.continuous

theorem readSet_compact {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ W : Set ℍ, IsCompact W ∧ readSet r ⊆ W := by
  have hc : ContinuousOn (diskLift 1) (closedBall 0 r) :=
    fun _ hz => (diskLift_smooth _ (closedBall_subset_ball hr.2 hz)).continuousAt.continuousWithinAt
  refine ⟨_,(isCompact_closedBall _ _).image_of_continuousOn hc,fun z hz => ?_⟩
  exact ⟨diskRead 1 z,mem_closedBall_zero_iff.mpr (le_of_lt hz),by
    simpa only [inv_one] using diskLift_read 1 z⟩

theorem readSet_exhausts {K : Set ℍ} (hK : IsCompact K) :
    ∃ r ∈ Ioo (0:ℝ) 1, K ⊆ readSet r := by
  have hc : Continuous (fun z => ‖diskRead 1 z‖) :=
    (continuous_iff_continuousAt.mpr fun z => (diskRead_smooth 1 z).continuousAt).norm
  obtain ⟨z,hz,hm⟩ := (hK.insert UpperHalfPlane.I).exists_isMaxOn (insert_nonempty _ _)
    hc.continuousOn
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp (diskRead_mem 1 z))
  exact ⟨r,⟨lt_of_le_of_lt (norm_nonneg _) hr,hr'⟩,fun w hw =>
    (hm (mem_insert_of_mem _ hw)).trans_lt hr⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
