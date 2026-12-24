import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free

/-! Finite morphisms over an affine integral base are finite flat of
their generic rank on a principal open containing the generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry

universe u

variable (R A : Type u) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

private theorem free_principal_tensor [Module.FinitePresentation R A] :
    ∃ r : R, r ≠ 0 ∧ Module.Free (Localization.Away r) (Localization.Away r ⊗[R] A) ∧
      Module.finrank (Localization.Away r) (Localization.Away r ⊗[R] A) =
        Module.finrank (FractionRing R) (FractionRing R ⊗[R] A) := by
  let K := FractionRing R
  let k := TensorProduct.mk R K A 1
  let : IsLocalizedModule (nonZeroDivisors R) k :=
    inferInstanceAs (IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K A 1))
  obtain ⟨r, hr, hfree, hrank⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers (nonZeroDivisors R) k K
  let S := Submonoid.powers r
  let B := Localization.Away r
  let b := TensorProduct.mk R B A 1
  let : IsLocalizedModule S b :=
    inferInstanceAs (IsLocalizedModule (Submonoid.powers r) (TensorProduct.mk R B A 1))
  let e := (IsLocalizedModule.iso S b).extendScalarsOfIsLocalization S B
  let : Module.Free B (LocalizedModule.Away r A) := hfree
  exact ⟨r, nonZeroDivisors.ne_zero hr, Module.Free.of_equiv e, e.finrank_eq.symm.trans hrank⟩

/-- The Cartesian pullback of a finite affine morphism to one principal
open at the generic point is finite flat of constant generic rank. -/
theorem exists_actualFiniteAffineGenericFlatRestriction [IsNoetherianRing R] [Module.Finite R A] :
    ∃ r : R, r ≠ 0 ∧
      let j := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
      let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
      let a := pullback.fst j f
      genericPoint (Spec (CommRingCat.of R)) ∈ j.opensRange ∧
        IsFinite a ∧ Flat a ∧
        ∀ y, a.finrank y = Module.finrank (FractionRing R) (FractionRing R ⊗[R] A) := by
  let : Module.FinitePresentation R A := Module.finitePresentation_of_finite R A
  obtain ⟨r, hr, hfree, hrank⟩ := free_principal_tensor R A
  let B := Localization.Away r
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let a := pullback.fst j f
  let b := Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] A)))
  let e := pullbackSpecIso R B A
  have ha : e.hom ≫ b = a := pullbackSpecIso_hom_fst' R B A
  let : IsFinite f := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R A))
  let hFinite : IsFinite a := MorphismProperty.pullback_fst (P := @IsFinite) j f inferInstance
  let : IsFinite a := hFinite
  let : IsFinite b := by
    have hb : e.inv ≫ a = b := by
      rw [← ha, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← hb]
    infer_instance
  let : Module.Free B (B ⊗[R] A) := hfree
  let : Flat b := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  refine ⟨r, hr, ?_, hFinite, ?_, ?_⟩
  · change genericPoint _ ∈ j.opensRange
    have hj : j.opensRange = PrimeSpectrum.basicOpen r :=
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) r
    rw [hj, genericPoint_eq_bot_of_affine (CommRingCat.of R)]
    change r ∉ (⊥ : PrimeSpectrum R).asIdeal
    simpa only [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] using hr
  · change Flat a
    rw [← ha]
    infer_instance
  · intro y
    change a.finrank y = _
    rw [← ha, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_SpecMap_algebraMap,
      Module.rankAtStalk_eq_finrank_of_free, hrank]
    exact Pi.natCast_apply _ _

end WP.AlgebraicGeometry
