import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! First-order expansion in the sections of an actual affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

def expand {U : X.Opens} (hu : IsAffineOpen U) : (Γ(X, U))[ε] ≃+* Γ(Y, j ⁻¹ᵁ U) := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K[ε] Γ(Y, j ⁻¹ᵁ U) := (affineGroundConstants p (j ⁻¹ᵁ U)).hom.toAlgebra
  exact ((actualTensorDualNumberAlgEquiv K Γ(X, U)).symm.toRingEquiv.trans
    (Algebra.TensorProduct.comm K Γ(X, U) K[ε]).toRingEquiv).trans
      (affineSectionTensorEquiv H U hu).toRingEquiv

variable {U : X.Opens} (hu : IsAffineOpen U)

theorem expand_inl (x : Γ(X, U)) : expand H hu (inl x) = j.app U x := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K[ε] Γ(Y, j ⁻¹ᵁ U) := (affineGroundConstants p (j ⁻¹ᵁ U)).hom.toAlgebra
  rw [← actualTensorDualNumberAlgEquiv_left K Γ(X, U) x]
  simp only [expand, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_tmul,
    affineSectionTensorEquiv_tmul, map_one, one_mul]

theorem expand_eps : expand H hu ε = affineGroundConstants p (j ⁻¹ᵁ U) ε := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K[ε] Γ(Y, j ⁻¹ᵁ U) := (affineGroundConstants p (j ⁻¹ᵁ U)).hom.toAlgebra
  rw [← actualTensorDualNumberAlgEquiv_eps K Γ(X, U)]
  simp only [expand, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_tmul,
    affineSectionTensorEquiv_tmul, map_one, mul_one]

theorem expand_apply (z : (Γ(X, U))[ε]) :
    expand H hu z = j.app U z.fst + j.app U z.snd * affineGroundConstants p (j ⁻¹ᵁ U) ε := by
  rw [← expand_inl H hu, ← expand_inl H hu, ← expand_eps H hu, ← map_mul, ← map_add]
  congr 1
  change z = inl z.fst + inl z.snd * inr (1 : Γ(X, U))
  rw [inl_mul_inr, smul_eq_mul, mul_one]
  ext <;> simp

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
