import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingFlatten
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingIsotopy

/-! One regular complex germ suffices for the orientation marking of the cover. -/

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

theorem oriented (F : ℍ ≃ₜ ℍ) (z : ℍ)
    (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z)
    (k : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F.symm (F z)) :
    IsotopicToIdentity F := by
  let d := min z.im (F z).im / 2
  have hd : 0 < d := half_pos (lt_min z.im_pos (F z).im_pos)
  have ht : d < min z.im (F z).im := half_lt_self (lt_min z.im_pos (F z).im_pos)
  have hx := ht.trans_le (min_le_left _ _)
  have hy := ht.trans_le (min_le_right _ _)
  let H := flatten hd
  let f := H.symm.trans (F.trans H)
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f (H z) := by
    exact (flatten_smooth hd hy).comp_of_eq
      (h.comp_of_eq (flatten_inverse hd hx) (H.symm_apply_apply z))
        (congrArg F (H.symm_apply_apply z))
  have hk : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f.symm (f (H z)) := by
    have he : f (H z) = H (F z) := congrArg (H ∘ F) (H.symm_apply_apply z)
    rw [he]
    exact (flatten_smooth hd hx).comp_of_eq
      (k.comp_of_eq (flatten_inverse hd hy) (H.symm_apply_apply (F z)))
        ((congrArg F.symm (H.symm_apply_apply (F z))).trans (F.symm_apply_apply z))
  have he : H.trans (f.trans H.symm) = F := by
    apply Homeomorph.ext
    intro y
    change H.symm (H (F (H.symm (H y)))) = F y
    rw [H.symm_apply_apply, H.symm_apply_apply]
  have hi := coordinate_isotopy H f (H z) (hf.contDiffAt.differentiableAt (by simp))
    (hk.contDiffAt.differentiableAt (by simp))
  rwa [he] at hi

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
