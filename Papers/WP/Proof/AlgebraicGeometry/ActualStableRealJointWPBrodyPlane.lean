import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLift

/-! Holomorphic planes in the unfilled part lift globally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open Physical.Liouville
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


theorem lift_plane (B : ℂ → FilledPoint Γ)
    (hb : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z, B z ∈ range (oldPoint Γ))
    (v : ℍ) (hv : B 0 = oldPoint Γ (π₀ v)) :
    ∃ H : ℂ → ℍ, H 0 = v ∧ (∀ z, B z = oldPoint Γ (π₀ (H z))) ∧
      ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z := by
  classical
  let W := (oldInclusionPartial Γ).symm ∘ B
  have hw (z : ℂ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z := by
    obtain ⟨p, hp⟩ := ho z
    exact ((unfill_analytic Γ p).of_le (by simp)).comp_of_eq (hb z) hp.symm
  have hv' : π₀ v = W 0 := by
    simp only [W, Function.comp_apply, hv, oldPartial_symm_oldPoint]
  have hc := OrbitSurface.projection_isCoveringMap Γ
  have hw' : Continuous W := continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt
  obtain ⟨L, ⟨hu, hh⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    ⟨W,hw'⟩ 0 v hv'
  let H := fun z => L z
  have he (z) : π₀ (H z) = W z := congrFun hh z
  have hC : Continuous H := L.continuous
  refine ⟨H,hu,?_,?_⟩
  · intro z
    obtain ⟨p, hp⟩ := ho z
    simp only [he z, W, Function.comp_apply, ← hp, oldPartial_symm_oldPoint]
  intro z
  let l := OrbitSurface.localInverse Γ (H z)
  have hs : π₀ (H z) ∈ l.source :=
    hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ht : H z ∈ l.target := hc.isLocalHomeomorph.self_mem_localInverseAt_target
  have h := OrbitSurface.analyticAt_localInverse Γ (H z) hs
  apply ((h.of_le (by simp)).comp_of_eq (hw z) (he z).symm).congr_of_eventuallyEq
  filter_upwards [hC.continuousAt.eventually (l.open_target.mem_nhds ht)] with w hm
  change H w = l (W w)
  rw [← he w]
  have hi := l.right_inv hm
  rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ (H z)] at hi
  exact hi.symm

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
