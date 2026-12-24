import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasRealCoordinates

/-! Smooth Poincaré branches in the algebraic parameter of the marked family. -/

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


open Beltrami ComplexEtale

variable {m : ℕ} (b : ℍ) (F : ℍ ≃ₜ ℍ) (L : RealModel m → ℍ ≃ₜ ℍ)

local notation "H" => centredDisk b F L
local notation "V" => RealModel m
local notation "X" => Model m
local notation "C₀" => complexify m

def calibratedMap (v : X × ℂ) : ℂ :=
  calibratedUpper b F L ((C₀).symm v.1, v.2)

theorem calibrated_map_regular {μ : V → Coeff} {x : V} {d : ℝ}
    (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hd : 0 < d)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) d → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) d) :
    ∀ᶠ p in 𝓝 (C₀ x, (0 : ℂ)), RegularMap (calibratedMap b F L) p := by
  let R := fun p : X × ℂ => ((C₀).symm p.1, p.2)
  have he : R (C₀ x, 0) = (x, 0) := by simp [R]
  have hs₀ : ContDiffAt ℝ ω R (C₀ x, 0) :=
    ((C₀).symm.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have hi : ContDiffAt ℝ ω (calibratedUpper b F L) (R (C₀ x, 0)) := by
    rw [he]
    exact calibrated_upper_smooth b F L hμ h₀ hd hs h
  have ht : Tendsto R (𝓝 (C₀ x, 0)) (𝓝 (x, 0)) := he ▸ hs₀.continuousAt
  have hm : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), diskSolution (H p.1) (μ p.1) d ∧
      p.2 ∈ 𝔻₀ ∧ p.2 ∈ ball (0 : ℂ) d :=
    by
      filter_upwards [continuousAt_fst.eventually h,
        continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) one_pos),
        continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) hd)] with y hy hy₁ hy₂
      exact ⟨hy, hy₁, hy₂⟩
  filter_upwards [ht.eventually hm, (hi.comp _ hs₀).eventually (by simp)] with v hv ht'
  have hh : DifferentiableOn ℂ (H (R v).1) (ball (0 : ℂ) d) :=
    fun z hz => (hv.1.2.2.2.1 z hz).differentiableWithinAt
  obtain ⟨ha, hn⟩ := calibrated_upper_hol b F L hv.1 hv.2.1
    (hh.analyticOnNhd isOpen_ball _ hv.2.2)
  exact ⟨ht'.of_le (by simp), UpperHalfPlane.im_pos _, ha.differentiableAt, hn⟩


end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
