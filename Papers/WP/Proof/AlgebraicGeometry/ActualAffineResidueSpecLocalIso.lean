import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueLocalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeSpecFibreIso

/-! A literal Cartesian residue isomorphism yields actual affine scheme
isomorphisms on the original localizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Near a point above the chosen base residue, the original affine scheme comparison
is an isomorphism on actual nested principal charts. -/
theorem actualAffineRelativeMap_exists_nested_specIso_of_residueFibreIso
    [Module.FinitePresentation A B] [Module.Flat R B] (x : PrimeSpectrum A)
    (h : IsIso (actualAffineRelativeBaseChangeMap R A B
      (x.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ (a : A) (b : Localization.Away a),
      x ∈ Set.range (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away a) (Localization.Away b))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) ∧
      IsIso (Spec.map (CommRingCat.ofHom
        (Localization.awayMap (Localization.awayMap (algebraMap A B) a) b))) := by
  let k := (x.comap (algebraMap R A)).asIdeal.ResidueField
  let c := CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id R k) (IsScalarTower.toAlgHom R A B)).toRingHom
  let : IsIso (actualAffineRelativeBaseChangeMap R A B k) := h
  have hSpec : IsIso (Spec.map c) := by
    have e := actualAffineRelativeBaseChangeMap_tensor R A B k
    have e' : Spec.map c = (actualAffineBaseChangeTensorIso R B k).inv ≫
        actualAffineRelativeBaseChangeMap R A B k ≫
          (actualAffineBaseChangeTensorIso R A k).hom := by
      rw [← Category.assoc, e]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e']
    infer_instance
  let : IsIso c := by
    let : IsIso (Scheme.Spec.map c.op) := hSpec
    let : IsIso c.op := isIso_of_reflects_iso c.op Scheme.Spec
    exact isIso_of_op c
  have hcoef := (ConcreteCategory.isIso_iff_bijective c).mp inferInstance
  obtain ⟨a, _, p, hp, b, hb, hbIso⟩ :=
    affineAlgebra_exists_nested_away_bijective_of_relativeFibre x hcoef
  refine ⟨a,b,?_,?_⟩
  · have hbp : p ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (Localization.Away a) (Localization.Away b))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away b) b]
      exact hb
    obtain ⟨r,hr⟩ := hbp
    exact ⟨r,(congrArg (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) hr).trans hp⟩
  · let d := CommRingCat.ofHom (Localization.awayMap (Localization.awayMap (algebraMap A B) a) b)
    let : IsIso d := (ConcreteCategory.isIso_iff_bijective d).mpr hbIso
    infer_instance

end WP.AlgebraicGeometry
