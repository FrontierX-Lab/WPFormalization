import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentResidueSurjectivity
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeSpecFibreIso

/-! An actual affine map over a nilpotent local base is an isomorphism
if its closed-fibre map is an isomorphism and its original source is flat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

/-- Reduction modulo a nilpotent maximal ideal detects whether any
actual module is zero. -/
theorem actualModule_subsingleton_of_nilpotent_residueSubsingleton
    {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : Subsingleton ((IsLocalRing.ResidueField R) ⊗[R] M)) : Subsingleton M := by
  let d : R →ₗ[R] M := 0
  have hSurj : Function.Surjective (d.lTensor (IsLocalRing.ResidueField R)) :=
    fun q => ⟨0,h.elim _ _⟩
  have hd := actualLinearMap_surjective_of_nilpotent_residueSurjective d hNil hSurj
  refine (subsingleton_iff_forall_eq 0).mpr fun m => ?_
  obtain ⟨x,hx⟩ := hd m
  exact hx.symm

/-- A map to a flat actual module over a local ring with nilpotent maximal
ideal is bijective as soon as its closed-residue map is bijective. -/
theorem actualLinearMap_bijective_of_nilpotent_residueBijective
    {R A B : Type} [CommRing R] [IsLocalRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [Module.Flat R B] (d : A →ₗ[R] B)
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : Function.Bijective (d.lTensor (IsLocalRing.ResidueField R))) :
    Function.Bijective d := by
  let k := IsLocalRing.ResidueField R
  let N := LinearMap.ker d
  let i := N.subtype
  have hd := actualLinearMap_surjective_of_nilpotent_residueSurjective d hNil h.surjective
  have hi : Function.Injective (i.lTensor k) :=
    d.lTensor_injective_of_exact_of_flat hd i N.subtype_injective d.exact_subtype_ker_map k
  have hN : Subsingleton (k ⊗[R] N) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun z => hi (h.injective ?_)
    rw [map_zero, map_zero]
    change ((d.lTensor k).comp (i.lTensor k)) z = 0
    rw [← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
    rfl
  let hN₀ := actualModule_subsingleton_of_nilpotent_residueSubsingleton hNil hN
  have hKer : LinearMap.ker d = ⊥ := by
    apply bot_unique
    intro x hx
    exact (Submodule.mem_bot (R := R) (M := A)).mpr
      (congrArg (fun z : N => z.val) (hN₀.elim ⟨x,hx⟩ 0))
  exact ⟨LinearMap.ker_eq_bot.mp hKer,hd⟩

set_option maxHeartbeats 1100000 in
-- The genuine affine fibre map is used via the original tensor coordinates.
/-- Over any local base with nilpotent maximal ideal, a genuine affine
comparison with flat original source is determined by its actual closed fibre. -/
theorem actualAffineRelativeMap_isIso_of_nilpotent_closedFibre
    {R A B : Type} [CommRing R] [IsLocalRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.Flat R B]
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : IsIso (actualAffineRelativeBaseChangeMap R A B (IsLocalRing.ResidueField R))) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let k := IsLocalRing.ResidueField R
  let f := IsScalarTower.toAlgHom R A B
  let c := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R k) f).toRingHom
  let : IsIso (actualAffineRelativeBaseChangeMap R A B k) := h
  have hSpec : IsIso (Spec.map c) := by
    have e := actualAffineRelativeBaseChangeMap_tensor R A B k
    have he : Spec.map c =
        (actualAffineBaseChangeTensorIso R B k).inv ≫
          actualAffineRelativeBaseChangeMap R A B k ≫
            (actualAffineBaseChangeTensorIso R A k).hom := by
      rw [← Category.assoc, e]
      simp [c,f]
      rfl
    rw [he]
    infer_instance
  let : IsIso (Scheme.Spec.map c.op) := hSpec
  let : IsIso c.op := isIso_of_reflects_iso c.op Scheme.Spec
  let : IsIso c := isIso_of_op c
  have hT : Function.Bijective (f.toLinearMap.lTensor k) :=
    (ConcreteCategory.isIso_iff_bijective c).mp inferInstance
  let d := CommRingCat.ofHom (algebraMap A B)
  let : IsIso d := (ConcreteCategory.isIso_iff_bijective d).mpr
    (actualLinearMap_bijective_of_nilpotent_residueBijective f.toLinearMap hNil hT)
  infer_instance

end WP.AlgebraicGeometry
