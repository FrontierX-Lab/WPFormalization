import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftData

/-! Noncritical branches of calibrated developing maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


open Beltrami BorderedWP

variable (b : ℍ) (F : ℍ ≃ₜ ℍ) (L : E → ℍ ≃ₜ ℍ)


local notation "H" => centredDisk b F L


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_upper_inj (y : E) :
    InjOn (fun w => calibratedUpper b F L (y, w)) 𝔻₀ := by
  intro u hu v hv huv
  have he : diskLift b.toSL2R u = diskLift b.toSL2R v :=
    F.symm.injective ((calibratedLift b F L y).injective (UpperHalfPlane.coe_injective huv))
  rw [← diskRead_lift b.toSL2R hu, ← diskRead_lift b.toSL2R hv, he]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_upper_hol {y : E} {ν : Coeff} {d : ℝ} (h : diskSolution (H y) ν d)
    {z : ℂ} (hz : z ∈ 𝔻₀) (ha : AnalyticAt ℂ (H y) z) :
    AnalyticAt ℂ (fun w => calibratedUpper b F L (y, w)) z ∧
      deriv (fun w => calibratedUpper b F L (y, w)) z ≠ 0 := by
  have hn : ‖Beltrami.phase (H y) * H y z‖ < 1 := by
    rw [norm_mul, phase_unit h, one_mul]
    exact diskMove_mem _ _ _ _ _
  have hg : AnalyticAt ℂ (fun w => calibratedUpper b F L (y, w)) z := by
    simp_rw [calibrated_upper_apply b F L h]
    have hh := analyticAt_const (v := Beltrami.phase (H y)) |>.mul ha
    unfold inverseCayley
    exact (analyticAt_const.mul (analyticAt_const.add hh)).div
      (analyticAt_const.sub hh) (one_sub_ne_zero_of_norm_lt_one _ hn)
  exact ⟨hg, Uniformization.deriv_ne_zero_of_injOn hg (isOpen_ball.mem_nhds hz)
    (calibrated_upper_inj b F L y)⟩


end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
