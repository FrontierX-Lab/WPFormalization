import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeckCentralizer

/-! The deck action of a finite-area quotient cannot be conjugate to plane automorphisms. -/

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

open WP.V5.RootedHolonomy
open WP.V5.Stage1.CoherentLift

theorem not_abelian (R : CofiniteSurfaceGroup) (h : ∀ a b : Deck R.val, Commute a b) :
    False := by
  let Γ := Deck R.val
  have hn : ¬ IsCyclic Γ := deck_not_isCyclic_of_finite_area R.val R.property.2
  let : Nontrivial Γ := by
    by_contra he
    let : Subsingleton Γ := not_nontrivial_iff_subsingleton.mp he
    exact hn inferInstance
  let : DiscreteTopology Γ := R.val.property.1
  let : IsCancelSMul Γ ℍ := native_free_of_torsionFree Γ R.val.property.2
  obtain ⟨c, hc⟩ := exists_ne (1 : Γ)
  have hc' : (c : PSL2) ≠ 1 := fun h => hc (Subtype.ext h)
  obtain ⟨d, _, _, hCent⟩ := PositiveFrame.exists_cyclic_centralizer Γ c.val c.property hc'
  let f : Γ →* Subgroup.zpowers d :=
    { toFun := fun a => ⟨a.val, (hCent a.val a.property).mp ((h c a).map Γ.subtype)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  exact hn (isCyclic_of_injective f fun _ _ he =>
    Subtype.ext (congrArg (fun g : Subgroup.zpowers d => (g : PSL2)) he))

def conjugate {N : Type} [TopologicalSpace N] (F : ℍ ≃ₜ N) (a : PSL2) : N ≃ₜ N :=
  F.symm.trans ((Homeomorph.smul a).trans F)

theorem no_plane (R : CofiniteSurfaceGroup) (F : ℍ ≃ₜ ℂ)
    (h : ∀ a : Deck R.val, Differentiable ℂ (conjugate F a.val)) : False := by
  let _ : IsCancelSMul (Deck R.val) ℍ :=
    native_free_of_torsionFree _ R.val.property.2
  have ht (a : Deck R.val) (z : ℍ) :
      F (a • z) = F z + conjugate F a.val 0 := by
    by_cases ha : a = 1
    · subst a
      simp [conjugate]
    have hf (x : ℂ) : conjugate F a.val x ≠ x := by
      intro hx
      apply ha
      apply IsCancelSMul.eq_one_of_smul (x := F.symm x)
      exact F.injective (hx.trans (F.apply_symm_apply x).symm)
    have he := translation (conjugate F a.val) (h a) (h a⁻¹) hf (F z)
    change F (a • F.symm (F z)) = _ at he
    rwa [F.symm_apply_apply] at he
  apply not_abelian R
  intro a b
  let z := UpperHalfPlane.I
  have hs : (a * b) • z = (b * a) • z := by
    apply F.injective
    rw [mul_smul, mul_smul, ht, ht, ht, ht, add_right_comm]
  exact inv_mul_eq_one.mp (IsCancelSMul.eq_one_of_smul
    (show ((a * b)⁻¹ * (b * a)) • z = z from by rw [mul_smul, ← hs, inv_smul_smul]))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
