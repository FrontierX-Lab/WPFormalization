import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLift

/-! An unramified analytic disk bounds the pulled-back hyperbolic density. -/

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


theorem disk_area {r : ℝ} (hr : 0 < r) (B : ℂ → FilledPoint Γ)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z ∈ ball (0 : ℂ) r, B z ∈ range (oldPoint Γ))
    {g : ℂ → FilledPoint Γ} {t : ℂ → ℂ} (hg : Immerses Γ g 0)
    (he : B =ᶠ[𝓝 0] g ∘ t) (ht : AnalyticAt ℂ t 0)
    (hz : t 0 = 0) (hn : deriv t 0 ≠ 0) :
    Real.exp (areaLog g 0) * Complex.normSq (deriv t 0) ≤ 8 / r ^ 2 := by
  have hi := ho 0 (mem_ball_self hr)
  have h₀ : B 0 = g 0 := by rw [he.self_of_nhds,Function.comp_apply,hz]
  obtain ⟨a, ha⟩ := regular_area hg (h₀ ▸ hi)
  have h := ha.self_of_nhds
  obtain ⟨v,hv,hv'⟩ := h.2.2.2.2
  obtain ⟨H,hH,hB,hC⟩ := lift_disk Γ hr B hb ho v (h₀.trans hv')
  let b := fun z => (H z : ℂ)
  have hd : DifferentiableOn ℂ b (ball (0 : ℂ) r) := by
    intro z h'
    exact ((UpperHalfPlane.contMDiff_coe _).comp z (hC z h')).contDiffAt.differentiableAt
      (by simp) |>.differentiableWithinAt
  have hs := h.2.2.1
  have hdt : DifferentiableAt ℂ a (t 0) := by rw [hz]; exact hs.2.1
  have heq : b =ᶠ[𝓝 0] a ∘ t := by
    let l := OrbitSurface.localInverse Γ v
    have hm : v ∈ l.target := (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
      |>.self_mem_localInverseAt_target
    have hu := (hC 0 (mem_ball_self hr)).continuousAt.tendsto
    rw [hH] at hu
    have ht' := ht.continuousAt.tendsto
    rw [hz] at ht'
    have ht₀ := h.1.continuousAt.tendsto.comp ht'
    rw [← hv] at ht₀
    have hq := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ l.open_target
    filter_upwards [ball_mem_nhds (0 : ℂ) hr, hu.eventually (l.open_target.eventually_mem hm),
      ht₀.eventually (hq.eventually_mem ⟨v,hm,rfl⟩), he,
      ht'.eventually ha] with z h₁ h₂ h₃ h₄ h₅
    obtain ⟨w,hw,hw'⟩ := h₅.2.2.2.2
    obtain ⟨w',h₃,h₃'⟩ := h₃
    have hi' : w' = w := UpperHalfPlane.isEmbedding_coe.injective (h₃'.trans hw.symm)
    subst w'
    have hπ : π₀ (H z) = π₀ w :=
      (oldPoint_isOpenEmbedding Γ).injective ((hB z h₁).symm.trans (h₄.trans hw'))
    have h₆ : l.symm (H z) = l.symm w := by
      rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ v]
      exact hπ
    exact (congrArg (fun w : ℍ => (w : ℂ)) (l.symm.injOn h₂ h₃ h₆)).trans hw
  let R := Real.exp (areaLog g 0) * Complex.normSq (deriv t 0)
  have hR : 0 < R := mul_pos (Real.exp_pos _) (Complex.normSq_pos.mpr hn)
  have hp : PullMetric (Real.log R) b 0 := by
    refine ⟨(H 0).im_pos, (hdt.comp _ ht.differentiableAt).congr_of_eventuallyEq heq, ?_⟩
    rw [Real.exp_log hR, heq.deriv_eq, deriv_comp _ hdt ht.differentiableAt,
      Complex.normSq_mul,hz,← hs.2.2,heq.self_of_nhds,Function.comp_apply,hz]
    unfold R
    ring
  have hq := Physical.Boundary.developing_area hr hd (fun z _ => (H z).im_pos) hp
  rwa [Real.exp_log hR] at hq

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
