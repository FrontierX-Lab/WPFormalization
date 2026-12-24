import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyFamily

/-! Uniformizing maps and PSL words in one analytic gauge. -/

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


def calibratedLift (y : E) : ℍ ≃ₜ ℍ := (L y).trans (Homeomorph.smul (calibration b F L y))

def calibratedUpper (v : E × ℂ) : ℂ :=
  calibratedLift b F L v.1 (F.symm (diskLift b.toSL2R v.2))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_upper_apply {y : E} {ν : Coeff} {d : ℝ} (h : diskSolution (H y) ν d)
    (w : ℂ) :
    calibratedUpper b F L (y, w) = inverseCayley (Beltrami.phase (H y) * H y w) := by
  let z := calibratedLift b F L y (F.symm (diskLift b.toSL2R w))
  have h₀ : inverseCayley (cayley z) = (z : ℂ) :=
    congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply z)
  have hk : cayley z = Beltrami.phase (H y) * H y w := by
    change cayley (calibration b F L y • L y (F.symm (diskLift b.toSL2R w))) = _
    rw [calibration, mul_smul, disk_spin_apply h]
    rfl
  rw [hk] at h₀
  exact h₀.symm

theorem calibrated_upper_smooth {μ : E → Coeff} {d : ℝ}
    (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hd : 0 < d)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) d → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) d) :
    ContDiffAt ℝ ω (calibratedUpper b F L) (x, 0) := by
  have hg := Beltrami.phase_smooth hμ h₀ hd hs h
  have ha : ContDiffAt ℝ ω inverseCayley (Beltrami.phase (H x) * H x 0) := by
    rw [h.self_of_nhds.2.1, mul_zero]
    have ha : ContDiffAt ℂ ω inverseCayley 0 := by
      unfold inverseCayley
      exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
        (contDiffAt_const.sub contDiffAt_id) (show (1 : ℂ) - (0 : ℂ) ≠ 0 by simp)
    exact ha.restrict_scalars ℝ
  apply (ha.comp (x, 0) hg).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually h] with v hv
  exact calibrated_upper_apply b F L hv v.2


end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
