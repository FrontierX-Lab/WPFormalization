import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingShrink

/-! Reduce the germ of a plane homeomorphism to the identity derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local.FN
open scoped unitInterval

def normalizeGerm (f : ℂ ≃ₜ ℂ) (x a : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.addRight x).trans f).trans
    ((Homeomorph.subRight (f x)).trans (Homeomorph.mulLeft₀ a ha).symm)

theorem normalize_at (f : ℂ ≃ₜ ℂ) (x : ℂ) (hf : DifferentiableAt ℂ f x)
    (hk : DifferentiableAt ℂ f.symm (f x)) :
    ∃ (a : ℂ) (ha : a ≠ 0), let g := normalizeGerm f x a ha
      g 0 = 0 ∧ HasDerivAt g 1 0 ∧ HasDerivAt g.symm 1 0 := by
  have hid : f.symm ∘ f = id := funext f.symm_apply_apply
  have h := (hk.hasDerivAt.comp x hf.hasDerivAt).deriv.symm
  rw [hid, deriv_id] at h
  let a := deriv f x
  have ha : a ≠ 0 := right_ne_zero_of_mul_eq_one h
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · change a⁻¹ * (f (0 + x) - f x) = 0
    simp
  · have ht := ((hf.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' _).add_const x)
        (zero_add x).symm).sub_const (f x)).const_mul a⁻¹
    rw [mul_one, inv_mul_cancel₀ ha] at ht
    exact ht
  · have ht := (hk.hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id' _).const_mul a).add_const (f x)) (by simp)).sub_const x
    rw [mul_one, h] at ht
    exact ht

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
