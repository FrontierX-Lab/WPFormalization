import Papers.WP.Proof.AlgebraicGeometry.ActualSocleLocalRings

/-! Unobstructedness of the original stable marked groupoid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

open PencilSlice

set_option maxSynthPendingDepth 8 in
theorem affine_lifting : AffineLifting := by
  intro A _ _ _ σ ρ he x hx hm hk X _ q _ _ hn
  let R := A ⧸ Ideal.span ({x} : Set A)
  let B := Scheme.Γ.obj (Opposite.op X)
  let t := (Spec.preimage (X.isoSpec.inv ≫ q)).hom
  let _ : Algebra R B := t.toAlgebra
  let _ : Algebra A B := Algebra.compHom B (algebraMap A R)
  let _ : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq' rfl
  have ht : Spec.algebraMap R B = X.isoSpec.inv ≫ q := Spec.map_preimage _
  have ht' : Flat (Spec.algebraMap R B) := by rw [ht]; infer_instance
  have ht'' : LocallyOfFiniteType (Spec.algebraMap R B) := by rw [ht]; infer_instance
  let _ : Module.Flat R B := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp ht')
  let _ : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht'')
  have h : LocalLifts x B := local_rings x q X.isoSpec ht
    (local_affine_lifting σ ρ he x hx hm hk q hn)
  obtain ⟨Z, p, i, hZ, hp, hft, H⟩ := affine_result x hx hm hk h
  refine ⟨Z, p, X.isoSpec.hom ≫ i, hZ, hp, hft, ?_⟩
  apply H.of_iso X.isoSpec.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact ht
  · simp
  · simp

theorem unobstructed (g n : ℕ) : Unobstructed g n :=
  Unobstructed.of_affine_lifts affine_lifting

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
