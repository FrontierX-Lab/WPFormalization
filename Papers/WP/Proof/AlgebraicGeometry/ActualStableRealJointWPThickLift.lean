import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickArc

/-! A uniform area estimate on a genuine puncture-free analytic disk. -/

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


theorem lift_disk {r : ℝ} (hr : 0 < r) (B : ℂ → FilledPoint Γ)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z ∈ ball (0 : ℂ) r, B z ∈ range (oldPoint Γ))
    (v : ℍ) (hv : B 0 = oldPoint Γ (π₀ v)) :
    ∃ H : ℂ → ℍ, H 0 = v ∧ (∀ z ∈ ball (0 : ℂ) r, B z = oldPoint Γ (π₀ (H z))) ∧
      ∀ z ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z := by
  classical
  let D := ball (0 : ℂ) r
  let W := (oldInclusionPartial Γ).symm ∘ B
  have hw (z : ℂ) (hz : z ∈ D) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z := by
    obtain ⟨p, hp⟩ := ho z hz
    exact ((unfill_analytic Γ p).of_le (by simp)).comp_of_eq (hb z hz) hp.symm
  have hv' : π₀ v = W 0 := by
    simp only [W, Function.comp_apply, hv, oldPartial_symm_oldPoint]
  have hc := OrbitSurface.projection_isCoveringMap Γ
  have hw' : ContinuousOn W D := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hm : (0 : ℂ) ∈ D := mem_ball_self hr
  let _ := (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,hm⟩
  let _ : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨L, ⟨hu, hh⟩, _⟩ := hc.existsUnique_continuousMap_lifts
    ⟨D.domRestrict W, continuousOn_iff_continuous_domRestrict.mp hw'⟩ ⟨0,hm⟩ v hv'
  let H := fun z => if h : z ∈ D then L ⟨z,h⟩ else v
  have he (z) (hz : z ∈ D) : π₀ (H z) = W z := by
    rw [show H z = L ⟨z,hz⟩ from dite_eq_left hz]
    exact congrFun hh ⟨z,hz⟩
  have hC : ContinuousOn H D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hf : D.domRestrict H = L := funext fun z => dite_eq_left z.property
    rw [hf]
    exact L.continuous
  refine ⟨H, (dite_eq_left hm).trans hu, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp⟩ := ho z hz
    simp only [he z hz, W, Function.comp_apply, ← hp, oldPartial_symm_oldPoint]
  intro z hz
  let l := OrbitSurface.localInverse Γ (H z)
  have hs : π₀ (H z) ∈ l.source :=
    hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ht : H z ∈ l.target := hc.isLocalHomeomorph.self_mem_localInverseAt_target
  have h := OrbitSurface.analyticAt_localInverse Γ (H z) hs
  apply ((h.of_le (by simp)).comp_of_eq (hw z hz) (he z hz).symm).congr_of_eventuallyEq
  have hd := isOpen_ball.mem_nhds hz
  filter_upwards [hd,(hC.continuousAt hd).eventually (l.open_target.mem_nhds ht)] with w hw' hm
  change H w = l (W w)
  rw [← he w hw']
  have hi := l.right_inv hm
  rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ (H z)] at hi
  exact hi.symm

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
