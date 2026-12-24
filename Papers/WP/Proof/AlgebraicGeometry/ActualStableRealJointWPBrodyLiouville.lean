import Mathlib.Analysis.Complex.Liouville
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPlane

/-! Every holomorphic plane avoiding the filled cusps is constant. -/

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


theorem plane_constant (B : ℂ → FilledPoint Γ)
    (hb : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z, B z ∈ range (oldPoint Γ)) (z : ℂ) : B z = B 0 := by
  obtain ⟨p,hp⟩ := ho 0
  obtain ⟨v,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨H,_,he,hH⟩ := lift_plane Γ B hb ho v hp.symm
  let a := fun w => (H w : ℂ) + Complex.I
  have ha (w) : 1 ≤ ‖a w‖ := by
    have ht := Complex.im_le_norm (a w)
    rw [show (a w).im = (H w).im + 1 by simp [a]] at ht
    linarith [(H w).im_pos]
  have hd : Differentiable ℂ (fun w => (a w)⁻¹) := by
    intro w
    have h : DifferentiableAt ℂ (fun x => (H x : ℂ)) w :=
      ((UpperHalfPlane.contMDiff_coe _).comp w (hH w)).contDiffAt.differentiableAt (by simp)
    exact (h.add_const Complex.I).inv (norm_pos_iff.mp (zero_lt_one.trans_le (ha w)))
  have heq := hd.apply_eq_apply_of_bounded (isBounded_closedBall (x := (0 : ℂ))
    (r := 1) |>.subset (by
      rintro _ ⟨w,rfl⟩
      rw [mem_closedBall,dist_zero_right,norm_inv]
      exact inv_le_one_of_one_le₀ (ha w))) z 0
  have hh : H z = H 0 := UpperHalfPlane.isEmbedding_coe.injective
    (add_right_cancel (inv_injective heq))
  rw [he,he 0,hh]

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
