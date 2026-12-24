import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusAxis

/-! Complex orientation of both named sides of the actual marked waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.Joint
variable {G : SurfaceGroup} {a : PSLAxis G} (s : CutSides a)

theorem axis_sides :
    ∃ γ : ℂ → ℍ, (∀ t : ℝ, γ (t : ℂ) = a.axis t) ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 ∧
      (∃ δ : ℝ, 0 < δ ∧ Set.InjOn γ (Metric.ball 0 δ)) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (0 < z.im → γ z ∈ componentRegion a s.left) ∧
        (z.im < 0 → γ z ∈ componentRegion a s.right) := by
  let γ (z : ℂ) := s.normalization • axisPlane z
  have hr (t : ℝ) : γ (t : ℂ) = a.axis t := by rw [s.normalizedAxis, ← axisPlane_real]
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 := by
    have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => s.normalization • w) :=
      UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ s.normalization) (by simp)
    exact (hs _).comp 0 axisPlane_analytic
  have hi := (isometry_smul ℍ s.normalization).injective
  have hp : 0 < π / 2 := by positivity
  refine ⟨γ, hr, ha, ⟨π / 2, hp, fun z hz w hw he =>
    axisPlane_injective hz hw (hi he)⟩, ?_⟩
  have h₀ : γ 0 = a.axis 0 := by simpa using hr 0
  have hv : Tendsto γ (𝓝 0) (𝓝 (a.axis 0)) := h₀ ▸ ha.continuousAt
  filter_upwards [hv.eventually (axis_adjacent s), Metric.ball_mem_nhds (0 : ℂ) hp] with z hz hb
  obtain ⟨h₁, h₂⟩ := axisPlane_orientation hb
  rcases hz with (hz | hz) | hz
  · obtain ⟨t, ht⟩ := hz
    rw [s.normalizedAxis] at ht
    have he : (axisPlane z).re = 0 := by rw [← hi ht, axis_re]
    exact ⟨fun h => ((h₁ h).ne he).elim, fun h => ((h₂ h).ne' he).elim⟩
  · obtain ⟨x, hx, he⟩ := s.leftSide hz
    have ht : (axisPlane z).re < 0 := by rw [← hi he]; exact hx
    exact ⟨fun _ => hz, fun h => (lt_asymm ht (h₂ h)).elim⟩
  obtain ⟨x, hx, he⟩ := s.rightSide hz
  have ht : 0 < (axisPlane z).re := by rw [← hi he]; exact hx
  exact ⟨fun h => (lt_asymm ht (h₁ h)).elim, fun _ => hz⟩

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
