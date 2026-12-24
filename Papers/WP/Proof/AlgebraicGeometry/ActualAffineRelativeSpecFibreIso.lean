import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeFibreBijection
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual affine relative fibre isomorphisms under the tensor
identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

variable (R A B K : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing K]
  [Algebra R A] [Algebra R B] [Algebra R K] [Algebra A B] [IsScalarTower R A B]

private abbrev structureMap (E : Type) [CommRing E] [Algebra R E] :=
  Spec.map (CommRingCat.ofHom (algebraMap R E))

private abbrev relativeMap :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private abbrev tensorMap :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id R K) (IsScalarTower.toAlgHom R A B)).toRingHom)

/-- The actual pullback of affine structure maps is the spectrum of
the original base-first tensor algebra. -/
def actualAffineBaseChangeTensorIso :
    pullback (structureMap R A) (structureMap R K) ≅ Spec (CommRingCat.of (K ⊗[R] A)) :=
  pullbackSymmetry _ _ ≪≫ pullbackSpecIso R K A

/-- The actual base-changed affine map between the original pullbacks. -/
def actualAffineRelativeBaseChangeMap :
    pullback (structureMap R B) (structureMap R K) ⟶
      pullback (structureMap R A) (structureMap R K) :=
  pullback.lift (pullback.fst _ _ ≫ relativeMap A B) (pullback.snd _ _) (by
    rw [Category.assoc, ← pullback.condition]
    congr 1
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- Scalar extension of the ordinary algebra map agrees with the
actual scheme map between the two Cartesian pullbacks. -/
theorem actualAffineRelativeBaseChangeMap_tensor :
    (actualAffineBaseChangeTensorIso R B K).inv ≫ actualAffineRelativeBaseChangeMap R A B K =
      tensorMap R A B K ≫ (actualAffineBaseChangeTensorIso R A K).inv := by
  apply pullback.hom_ext
  · simp only [actualAffineRelativeBaseChangeMap, Category.assoc, pullback.lift_fst,
      actualAffineBaseChangeTensorIso, Iso.trans_inv, pullbackSymmetry_inv_comp_fst_assoc,
      pullbackSymmetry_inv_comp_fst,
      pullbackSpecIso_inv_snd_assoc, pullbackSpecIso_inv_snd, relativeMap, tensorMap,
      ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    apply congrArg (fun a : CommRingCat.of A ⟶ CommRingCat.of (K ⊗[R] B) => Spec.map a)
    ext x
    simp
  · simp only [actualAffineRelativeBaseChangeMap, Category.assoc, pullback.lift_snd,
      actualAffineBaseChangeTensorIso, Iso.trans_inv, pullbackSymmetry_inv_comp_snd,
      pullbackSpecIso_inv_fst, tensorMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 1
    ext x
    simp

/-- The actual finite affine map is an isomorphism as soon as its
original Cartesian residue-field maps are isomorphisms. -/
theorem actualAffineRelativeMap_isIso_of_specResidueFibres
    [Module.Finite A B] [Algebra.FinitePresentation A B] [Module.Flat R B]
    (h : ∀ p : PrimeSpectrum R,
      IsIso (actualAffineRelativeBaseChangeMap R A B p.asIdeal.ResidueField)) :
    IsIso (relativeMap A B) := by
  have hcoeff := affineAlgebra_bijective_of_relativeFibres (R := R) (A := A) (B := B) (fun p => by
    let k := p.asIdeal.ResidueField
    let c := CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R k) (IsScalarTower.toAlgHom R A B)).toRingHom
    let : IsIso (actualAffineRelativeBaseChangeMap R A B k) := h p
    have hc : IsIso (Spec.map c) := by
      have e := actualAffineRelativeBaseChangeMap_tensor R A B k
      have e' : Spec.map c =
          (actualAffineBaseChangeTensorIso R B k).inv ≫
          actualAffineRelativeBaseChangeMap R A B k ≫
            (actualAffineBaseChangeTensorIso R A k).hom := by
        rw [← Category.assoc, e]
        simp [tensorMap, c]
      rw [e']
      infer_instance
    have : IsIso c := by
      let : IsIso (Scheme.Spec.map c.op) := hc
      let : IsIso c.op := isIso_of_reflects_iso c.op Scheme.Spec
      exact isIso_of_op c
    exact (ConcreteCategory.isIso_iff_bijective c).mp inferInstance)
  let r := CommRingCat.ofHom (algebraMap A B)
  let : IsIso r := (ConcreteCategory.isIso_iff_bijective r).mpr hcoeff
  infer_instance

end WP.AlgebraicGeometry
