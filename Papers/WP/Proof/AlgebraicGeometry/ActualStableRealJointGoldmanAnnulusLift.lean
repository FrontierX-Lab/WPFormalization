import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingProjected

/-! Analytic lifting and displacement control from a single marked loop. -/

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
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open scoped unitInterval
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

theorem annulus_lift (B : ℍ → FilledPoint Γ)
    (hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B) (ho : ∀ z, B z ∈ range (oldPoint Γ))
    (u v : ℍ) (hv : B u = oldPoint Γ (π₀ v)) :
    ∃ H : ℍ → ℍ, H u = v ∧ (∀ z, B z = oldPoint Γ (π₀ (H z))) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ H := by
  let W := (oldInclusionPartial Γ).symm ∘ B
  have hw : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ W := by
    intro z
    obtain ⟨p, hp⟩ := ho z
    exact ((unfill_analytic Γ p).of_le (by simp)).comp_of_eq (hb z) hp.symm
  have hv' : π₀ v = W u := by
    simp only [W, Function.comp_apply, hv, oldPartial_symm_oldPoint]
  have hc := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨H, ⟨hu, hh⟩, _⟩ := hc.existsUnique_continuousMap_lifts ⟨W, hw.continuous⟩ u v hv'
  have he (z) : π₀ (H z) = W z := congrFun hh z
  refine ⟨H, hu, ?_, ?_⟩
  · intro z
    obtain ⟨p, hp⟩ := ho z
    simp only [he, W, Function.comp_apply, ← hp, oldPartial_symm_oldPoint]
  intro z
  let l := OrbitSurface.localInverse Γ (H z)
  have hs : π₀ (H z) ∈ l.source :=
    hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ht : H z ∈ l.target := hc.isLocalHomeomorph.self_mem_localInverseAt_target
  have h := OrbitSurface.analyticAt_localInverse Γ (H z) hs
  apply ((h.of_le (by simp)).comp_of_eq (hw z) (he z).symm).congr_of_eventuallyEq
  filter_upwards [H.continuous.continuousAt.eventually (l.open_target.mem_nhds ht)] with w hm
  change H w = l (W w)
  rw [← he]
  have hi := l.right_inv hm
  rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ (H z)] at hi
  exact hi.symm

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
