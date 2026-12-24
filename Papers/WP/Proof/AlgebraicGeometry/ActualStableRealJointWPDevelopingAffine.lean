import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRemovable

/-! A fixed-point-free holomorphic automorphism of the plane is a translation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

private def atInfinity (f : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := (f z⁻¹)⁻¹

private theorem infinity_diff (f : ℂ ≃ₜ ℂ) (hd : Differentiable ℂ f) (h : f 0 = 0) :
    DifferentiableAt ℂ (atInfinity f) 0 := by
  have ht : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact f.isClosedEmbedding.tendsto_cocompact
  have hc : ContinuousAt (atInfinity f) 0 := by
    have hv : Tendsto (atInfinity f) (𝓝[≠] (0 : ℂ)) (𝓝 (atInfinity f 0)) := by
      rw [show atInfinity f 0 = 0 by simp [atInfinity, h]]
      exact tendsto_inv₀_cobounded.comp (ht.comp tendsto_inv₀_nhdsNE_zero)
    simpa using continuousAt_update_same.mpr hv
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  have hm : f z⁻¹ ≠ 0 := fun he => inv_ne_zero hn (f.injective (he.trans h.symm))
  exact ((hd _).comp z (differentiableAt_inv hn)).inv hm

private theorem normalized (f : ℂ ≃ₜ ℂ) (hd : Differentiable ℂ f)
    (hk : Differentiable ℂ f.symm) (h₀ : f 0 = 0) (h₁ : f 1 = 1) (z : ℂ) : f z = z := by
  have h' : f.symm 0 = 0 := f.injective (by rw [f.apply_symm_apply, h₀])
  refine Surface.reciprocal_rigidity f (atInfinity f) (atInfinity f.symm) hd
    (infinity_diff f hd h₀).continuousAt (infinity_diff f.symm hk h') h₀ h₁
    (by simp [atInfinity, h₀]) (by simp [atInfinity, h']) ?_ ?_ z
  · intro x
    simp [atInfinity]
  · intro x _
    simp [atInfinity]

theorem translation (f : ℂ ≃ₜ ℂ) (hd : Differentiable ℂ f)
    (hk : Differentiable ℂ f.symm) (hf : ∀ x, f x ≠ x) (z : ℂ) : f z = z + f 0 := by
  let a := f 1 - f 0
  have ha : a ≠ 0 := sub_ne_zero.mpr (f.injective.ne one_ne_zero)
  let g := (f.trans (Homeomorph.subRight (f 0))).trans (Homeomorph.mulLeft₀ a ha).symm
  have hg : Differentiable ℂ g := by
    change Differentiable ℂ (fun x => a⁻¹ * (f x - f 0))
    exact (differentiable_const _).mul (hd.sub_const _)
  have hq : Differentiable ℂ g.symm := by
    change Differentiable ℂ (fun x => f.symm (a * x + f 0))
    exact hk.comp (((differentiable_const _).mul differentiable_id).add_const _)
  have he (x : ℂ) : f x = a * x + f 0 := by
    have h := normalized g hg hq (show a⁻¹ * (f 0 - f 0) = 0 by simp)
      (show a⁻¹ * a = 1 from inv_mul_cancel₀ ha) x
    change a⁻¹ * (f x - f 0) = x at h
    apply sub_eq_iff_eq_add.mp
    rw [← congrArg (a * ·) h, mul_inv_cancel_left₀ ha]
  have h : a = 1 := by
    by_contra hn
    apply hf (f 0 / (1 - a))
    rw [he]
    have hx : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    field_simp
    ring
  rw [he, h, one_mul]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
