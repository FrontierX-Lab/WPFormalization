import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingReference

/-! Faithfulness, discreteness and torsion-freeness of the developed action. -/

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

variable {R : CofiniteSurfaceGroup} (ρ : FN.Representation R) (F : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.hom a • F z)

include he in
theorem faithful : Function.Injective ρ.hom := by
  let _ : IsCancelSMul (Deck R.val) ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree _ R.val.property.2
  intro a b h
  let z := UpperHalfPlane.I
  have hf : a • z = b • z := by
    apply F.injective
    change F ((a : PSL2) • z) = F ((b : PSL2) • z)
    rw [he, he, h]
  exact inv_mul_eq_one.mp (IsCancelSMul.eq_one_of_smul
    (show (a⁻¹ * b) • z = z from by rw [mul_smul, ← hf, inv_smul_smul]))

include he in
theorem discrete : DiscreteTopology ρ.hom.range := by
  let _ : IsCancelSMul (Deck R.val) ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree _ R.val.property.2
  let z := UpperHalfPlane.I
  obtain ⟨U, ho, hz, hi⟩ := (projection_local R).isLocallyInjective z
  let f := fun a : ρ.hom.range => F.symm (a.val • F z)
  have hc : Continuous f := F.symm.continuous.comp (continuous_subtype_val.smul continuous_const)
  apply discreteTopology_of_isOpen_singleton_one
  have hh : f ⁻¹' U = {1} := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := a.property
      have h : f a = b • z := by
        change F.symm (a.val • F z) = (b : PSL2) • z
        rw [← hb, ← he, F.symm_apply_apply]
      have hz' : b • z ∈ U := h ▸ show f a ∈ U from ha
      have heq : b = 1 := IsCancelSMul.eq_one_of_smul (hi hz' hz (projection_deck b z))
      exact Subtype.ext (hb.symm.trans (by rw [heq, map_one]; rfl))
    · rintro (rfl : a = 1)
      change F.symm ((1 : PSL2) • F z) ∈ U
      rwa [one_smul, F.symm_apply_apply]
  exact hh ▸ ho.preimage hc

include he in
theorem torsionFree : TorsionFree ρ.hom.range := by
  intro a m hm h
  obtain ⟨b, hb⟩ := a.property
  have hpow : ρ.hom (b ^ m) = ρ.hom 1 := by
    rw [map_pow, map_one, hb]
    exact congrArg (fun x : ρ.hom.range => x.val) h
  have heq := R.val.property.2 b m hm (faithful ρ F he hpow)
  exact Subtype.ext (hb.symm.trans (by rw [heq, map_one]; rfl))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
