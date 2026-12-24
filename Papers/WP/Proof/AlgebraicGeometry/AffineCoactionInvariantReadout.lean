import Papers.WP.Proof.AlgebraicGeometry.AffineCoactionInvariantModule

/-! The invariant kernel inclusion is the adjoint of the actual
affine descent recovery isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits TensorProduct
open CategoryTheory.Comonad.ComonadicityInternal
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

private abbrev extension := ModuleCat.extendScalars (algebraMap A B)
private abbrev restriction := ModuleCat.restrictScalars (algebraMap A B)

local instance affineCoactionInvariantReadoutComonadic : ComonadicLeftAdjoint (extension (A := A) (B := B)) :=
  comonadicExtendScalars (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

variable (D : AffineModuleCoactionDatum A B)

/-- The exact invariant section is read by the original adjunction
from the recovery map of the actual cover module. -/
theorem recoveredAffineModule_invariantKernel_apply (m : recoveredAffineModule D) :
    ((recoveredAffineModule_invariantKernel D) m : (restriction (A := A) (B := B)).obj D.A) =
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
        (recoveredAffineModule_coactionIso D).hom.f) m := by
  let adj := comonadicAdjunction (extension (A := A) (B := B))
  let G := restriction (A := A) (B := B)
  let F := Comonad.comparison adj
  let ad₁ := F.asEquivalence.toAdjunction
  let ad₂ := comparisonAdjunction adj
  let M := recoveredAffineModule D
  let f := G.map D.a
  let g := adj.unit.app (G.obj D.A)
  let e : M ≅ equalizer f g := (Adjunction.rightAdjointUniq ad₁ ad₂).app D
  let k := Preadditive.isLimitKernelForkOfFork (equalizerIsEqualizer f g)
  let q := k.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (affineCoactionInvariantDifference D))
  let recovery := (recoveredAffineModule_coactionIso D).hom
  have hq : q.hom ≫ ModuleCat.ofHom (affineCoactionInvariantDifference D).hom.ker.subtype =
      equalizer.ι f g :=
    IsLimit.conePointUniqueUpToIso_hom_comp k (ModuleCat.kernelIsLimit (affineCoactionInvariantDifference D))
      WalkingParallelPair.zero
  have hι : e.hom ≫ equalizer.ι f g = adj.homEquiv M D.A recovery.f := by
    have hCounit : (ad₂.counit.app D).f =
        (adj.homEquiv (equalizer f g) D.A).symm (equalizer.ι f g) :=
      comparisonAdjunction_counit_f_aux D
    have h := congrArg (fun h : F.obj M ⟶ D => h.f)
      (Adjunction.rightAdjointUniq_hom_app_counit ad₁ ad₂ D)
    apply (adj.homEquiv M D.A).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm, ← hCounit]
    exact h
  change (e.hom ≫ q.hom ≫ ModuleCat.ofHom (affineCoactionInvariantDifference D).hom.ker.subtype) m =
    (adj.homEquiv M D.A recovery.f) m
  rw [hq, hι]
  rfl

omit [Algebra A B] [Module.FaithfullyFlat A B] in
private theorem extensionTensorUnit (f : A →+* B) (a : Algebra A B) (ha : f.toAlgebra = a)
    (M : ModuleCat A) (m : M) :
    letI := a
    let eqMod : (ModuleCat.extendScalars f).obj M = ModuleCat.of B (B ⊗[A] M) := by
      cases ha
      rfl
    (eqToIso eqMod).hom ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m) = (1 : B) ⊗ₜ[A] m := by
  cases ha
  rfl

/-- On an original pure tensor the recovery frame gives the same literal
cover section as the inclusion of the invariant kernel. -/
theorem recoveredAffineModule_linearEquiv_one_tmul (m : recoveredAffineModule D) :
    recoveredAffineModule_linearEquiv D ((1 : B) ⊗ₜ[A] m) =
      ((recoveredAffineModule_invariantKernel D) m : (restriction (A := A) (B := B)).obj D.A) := by
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap A B)
  let M := recoveredAffineModule D
  let e := eqToIso (affineCoefficientExtension_obj (S := B) M)
  let α := (recoveredAffineModule_coactionIso D).hom.f
  have hUnit : e.hom (adj.unit.app M m) = (1 : B) ⊗ₜ[A] m :=
    extensionTensorUnit (algebraMap A B) inferInstance (toAlgebra_algebraMap) M m
  have h : e.inv ((1 : B) ⊗ₜ[A] m) = adj.unit.app M m := by
    rw [← hUnit]
    change (e.hom ≫ e.inv) (adj.unit.app M m) = _
    rw [Iso.hom_inv_id]
    rfl
  change α (e.inv ((1 : B) ⊗ₜ[A] m)) = _
  rw [h, recoveredAffineModule_invariantKernel_apply, Adjunction.homEquiv_unit]
  rfl

end WP.AlgebraicGeometry
