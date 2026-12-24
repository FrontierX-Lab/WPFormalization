import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickArea

/-! A covering disk bounds the area of every immersed germ factoring through it. -/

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


theorem factor_area {r : ℝ} (hr : 0 < r) (B : ℂ → FilledPoint Γ)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z ∈ ball (0 : ℂ) r, B z ∈ range (oldPoint Γ))
    {g : ℂ → FilledPoint Γ} {t : ℂ → ℂ} {w : ℂ} (hg : Immerses Γ g w)
    (he : g =ᶠ[𝓝 w] B ∘ t) (ht : DifferentiableAt ℂ t w) (hz : t w = 0) :
    Real.exp (areaLog g w) ≤ 8 / r ^ 2 * Complex.normSq (deriv t w) := by
  have hi := ho 0 (mem_ball_self hr)
  have h₀ : B 0 = g w := by rw [he.self_of_nhds,Function.comp_apply,hz]
  obtain ⟨a, ha⟩ := regular_area hg (h₀ ▸ hi)
  have h := ha.self_of_nhds
  obtain ⟨v,hv,hv'⟩ := h.2.2.2.2
  obtain ⟨H,hH,hB,hC⟩ := lift_disk Γ hr B hb ho v (h₀.trans hv')
  let b := fun z => (H z : ℂ)
  have hd : DifferentiableOn ℂ b (ball (0 : ℂ) r) := by
    intro z h'
    exact ((UpperHalfPlane.contMDiff_coe _).comp z (hC z h')).contDiffAt.differentiableAt
      (by simp) |>.differentiableWithinAt
  have hd' : DifferentiableAt ℂ b (t w) := by
    rw [hz]
    exact hd.differentiableAt (ball_mem_nhds _ hr)
  have heq : a =ᶠ[𝓝 w] b ∘ t := by
    let l := OrbitSurface.localInverse Γ v
    have hm : v ∈ l.target := (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
      |>.self_mem_localInverseAt_target
    have hu := (hC 0 (mem_ball_self hr)).continuousAt.tendsto
    rw [hH] at hu
    have ht' := ht.continuousAt.tendsto
    rw [hz] at ht'
    have ht₀ := h.1.continuousAt.tendsto
    rw [← hv] at ht₀
    have hq := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ l.open_target
    filter_upwards [ht'.eventually (ball_mem_nhds (0 : ℂ) hr),
      ht'.eventually (hu.eventually (l.open_target.eventually_mem hm)),
      ht₀.eventually (hq.eventually_mem ⟨v,hm,rfl⟩), he, ha] with z h₁ h₂ h₃ h₄ h₅
    obtain ⟨u,hu,hu'⟩ := h₅.2.2.2.2
    obtain ⟨u',h₃,h₃'⟩ := h₃
    have hi' : u' = u := UpperHalfPlane.isEmbedding_coe.injective (h₃'.trans hu.symm)
    subst u'
    have hπ : π₀ (H (t z)) = π₀ u :=
      (oldPoint_isOpenEmbedding Γ).injective ((hB _ h₁).symm.trans (h₄.symm.trans hu'))
    have h₆ : l.symm (H (t z)) = l.symm u := by
      rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ v]
      exact hπ
    exact (congrArg (fun w : ℍ => (w : ℂ)) (l.symm.injOn h₂ h₃ h₆)).trans hu |>.symm
  have hd₀ := heq.deriv_eq
  rw [deriv_comp w hd' ht,hz] at hd₀
  have hne := left_ne_zero_of_mul (hd₀.symm.trans_ne h.2.1)
  let R := Complex.normSq (deriv b 0) / (2 * (b 0).im ^ 2)
  have hpos : 0 < (b 0).im := (H 0).im_pos
  have hp : 0 < R := div_pos (Complex.normSq_pos.mpr hne) (by positivity)
  have hp' : PullMetric (Real.log R) b 0 := by
    rw [hz] at hd'
    refine ⟨hpos,hd',?_⟩
    rw [Real.exp_log hp]
    unfold R
    field_simp
  have hq := Physical.Boundary.developing_area hr hd (fun z _ => (H z).im_pos) hp'
  rw [Real.exp_log hp] at hq
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq (Complex.normSq_nonneg _))
  rw [h.2.2.2.1,branchLog,Real.exp_log (div_pos (Complex.normSq_pos.mpr h.2.1)
      (mul_pos (by norm_num) (pow_pos h.2.2.1.1 _))),hd₀,
    heq.self_of_nhds,Function.comp_apply,hz,Complex.normSq_mul]
  unfold R
  ring

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
