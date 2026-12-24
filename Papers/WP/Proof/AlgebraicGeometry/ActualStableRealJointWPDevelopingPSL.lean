import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPHalfPlaneRigidity

/-! The actual hyperbolic holonomy of a pulled-back finite-area deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

private theorem analytic {p : ℍ → M} {F : ℍ ≃ₜ ℍ} (hf : Coordinate p F)
    {a : PSL2} (ha : ∀ z : ℍ, p (a • z) = p z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (conjugate F a) := by
  intro z
  exact removable_at z _ (conjugate F a).continuous.continuousAt
    (Eventually.of_forall (hf.analytic ha))

private theorem ext_psl {a b : PSL2} (F : ℍ ≃ₜ ℍ)
    (h : ∀ z : ℍ, a • F z = b • F z) : a = b := by
  apply WP.V5.IntrinsicLift.psl_eq_of_agree_open _ _ univ isOpen_univ univ_nonempty
  intro w _
  obtain ⟨z, rfl⟩ := F.surjective w
  exact h z

theorem realize [IsManifold 𝓘(ℂ) ∞ M] (R : CofiniteSurfaceGroup)
    (p : ℍ → M) (h : IsLocalHomeomorph p)
    (hp : ∀ (a : Deck R.val) (z : ℍ), p ((a : PSL2) • z) = p z) :
    ∃ (ρ : FN.Representation R) (F : ℍ ≃ₜ ℍ),
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.hom a • F z) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ F.symm) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] (g : Z → ℍ) (z : Z),
        ContinuousAt g z → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ g) z →
          ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (F ∘ g) z := by
  obtain ⟨F, hF⟩ := half_plane R p h hp
  have ha (a : Deck R.val) : ∃ A : PSL2, ∀ z : ℍ, F ((a : PSL2) • z) = A • F z := by
    obtain ⟨A, hA⟩ := Physical.Disc.half_plane_rigidity (conjugate F a.val)
      (analytic hF (hp a)) (analytic hF (hp a⁻¹))
    refine ⟨QuotientGroup.mk A, fun z => ?_⟩
    have he := hA (F z)
    change F ((a : PSL2) • F.symm (F z)) = A • F z at he
    rwa [F.symm_apply_apply] at he
  choose A hA using ha
  let ρ : FN.Representation R := ⟨{
    toFun := A
    map_one' := ext_psl F (fun z => by rw [← hA, Subgroup.coe_one, one_smul, one_smul])
    map_mul' := fun a b => ext_psl F (fun z => by
      rw [← hA, Subgroup.coe_mul, mul_smul, hA a, hA b, mul_smul]) }⟩
  exact ⟨ρ, F, hA, hF⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
