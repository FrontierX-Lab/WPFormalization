import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteTypeDomainNormalizationAlgebra
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The normalization of the original integral scheme in its genuine
function field is finite over a characteristic zero field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original integral scheme's actual generic function-field point. -/
abbrev actualIntegralSchemeGenericPoint (X : Scheme.{0}) [IsIntegral X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The original integral scheme normalized in its own function field. -/
abbrev actualIntegralSchemeNormalization (X : Scheme.{0}) [IsIntegral X] : Scheme.{0} :=
  (actualIntegralSchemeGenericPoint X).normalization

/-- The original morphism from the scheme normalized in its own
function field. -/
abbrev actualIntegralSchemeNormalizationMap (X : Scheme.{0}) [IsIntegral X] :
    actualIntegralSchemeNormalization X ⟶ X :=
  (actualIntegralSchemeGenericPoint X).fromNormalization

set_option maxHeartbeats 800000 in
-- The inverse image of a nonempty open along the original field point is its whole spectrum.
private def actualGenericPointFieldAlgEquiv (X : Scheme.{0}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    let f := actualIntegralSchemeGenericPoint X
    let : Algebra Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    Γ(Spec X.functionField, f ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] X.functionField := by
  intro f _
  let D := Spec X.functionField
  have hg : genericPoint X ∈ U :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr (by simpa using ‹Nonempty U›)
  have hAll : f ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro x _
    change f x ∈ U
    have hx : (x : PrimeSpectrum X.functionField) = IsLocalRing.closedPoint X.functionField :=
      @Subsingleton.elim _ (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr
        (Field.toIsField X.functionField)) _ _
    rw [hx]
    simpa [f, actualIntegralSchemeGenericPoint] using hg
  let e := D.presheaf.mapIso (eqToIso hAll.symm).op ≪≫ Scheme.ΓSpecIso X.functionField
  have h : f.app U ≫ e.hom = X.germToFunctionField U := by
    change (X.fromSpecStalk (genericPoint X)).app U ≫ e.hom = _
    rw [X.fromSpecStalk_app hg]
    change (X.germToFunctionField U ≫ (Scheme.ΓSpecIso X.functionField).inv ≫
      D.presheaf.map (homOfLE le_top).op) ≫
        (D.presheaf.map ((eqToIso hAll.symm).op).hom ≫ (Scheme.ΓSpecIso X.functionField).hom) =
      X.germToFunctionField U
    have hRes : homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : D.Opens) from le_top) =
        (eqToIso hAll.symm).inv := Subsingleton.elim _ _
    rw [hRes, Iso.op_hom]
    simp only [Category.assoc, ← Functor.map_comp_assoc, ← op_comp, Iso.hom_inv_id, op_id]
    have hId := D.presheaf.map_id (op (⊤ : D.Opens))
    rw [hId, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact {
    toRingEquiv := e.commRingCatIsoToRingEquiv
    commutes' := fun a ↦ ConcreteCategory.congr_hom h a }

set_option maxHeartbeats 1000000 in
-- The entire original integral finite-type scheme is covered by actual affine closure rings.
/-- The normalization morphism of the original integral scheme of locally
finite type over a field of characteristic zero is finite. -/
theorem actualIntegralSchemeNormalizationMap_finite
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    IsFinite (actualIntegralSchemeNormalizationMap X) := by
  let f := actualIntegralSchemeGenericPoint X
  let _ : IsAffineHom f.fromNormalization := inferInstance
  refine ⟨fun U hU ↦ ?_⟩
  rcases isEmpty_or_nonempty U with hEmpty | hNonempty
  · have h : U = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact hEmpty.false ⟨x, hx⟩
    have hPre : f.fromNormalization ⁻¹ᵁ U = ⊥ := by rw [h]; rfl
    let _ : Subsingleton Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) :=
      ⟨fun a b ↦ f.normalization.IsSheaf.section_ext fun x hx ↦ False.elim (by
        simp [hPre] at hx)⟩
    exact RingHom.Finite.of_surjective _ (fun x ↦ ⟨0, Subsingleton.elim _ _⟩)
  · let _ : Nonempty U := hNonempty
    let A := Γ(X, U)
    let T := Γ(Spec X.functionField, f ⁻¹ᵁ U)
    let _ : Algebra A T := (f.app U).hom.toAlgebra
    let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appLE ⊤ U (by simp)
    let _ : Algebra K A := a.hom.toAlgebra
    let _ : Algebra.FiniteType K A :=
      (p.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
        (RingHom.FiniteType.of_surjective _ ((ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective))
    let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
    let _ : Module.Finite A (integralClosure A X.functionField) :=
      actualFiniteTypeDomain_integralClosure_finite K A X.functionField
    let e := actualGenericPointFieldAlgEquiv X U
    let _ : Module.Finite A (integralClosure A T) :=
      Module.Finite.of_surjective e.mapIntegralClosure.symm.toLinearMap
        e.mapIntegralClosure.symm.surjective
    rw [f.fromNormalization_app hU]
    exact (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).surjective).comp
        (RingHom.finite_algebraMap.mpr inferInstance)

/-- On each original nonempty affine open, the inverse-image functions
are the integral closure in the original function field. -/
def actualIntegralSchemeNormalization_affineSectionsIso
    (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Γ(actualIntegralSchemeNormalization X, (actualIntegralSchemeNormalizationMap X) ⁻¹ᵁ U) ≅
      CommRingCat.of (integralClosure Γ(X, U) X.functionField) := by
  let f := actualIntegralSchemeGenericPoint X
  let _ : Algebra Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  exact f.normalizationObjIso hU ≪≫
    (actualGenericPointFieldAlgEquiv X U).mapIntegralClosure.toRingEquiv.toCommRingCatIso

set_option maxHeartbeats 850000 in
-- Compare regular functions and the original coefficient inclusion on every affine chart.
/-- The original normalization morphism induces the actual inclusion
in the affine integral closure. -/
theorem actualIntegralSchemeNormalization_affineSectionsIso_app
    (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (actualIntegralSchemeNormalizationMap X).app U ≫
        (actualIntegralSchemeNormalization_affineSectionsIso X U hU).hom =
      CommRingCat.ofHom (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) := by
  let f := actualIntegralSchemeGenericPoint X
  let _ : Algebra Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  change f.fromNormalization.app U ≫
    (actualIntegralSchemeNormalization_affineSectionsIso X U hU).hom = _
  rw [f.fromNormalization_app hU]
  change (CommRingCat.ofHom (algebraMap Γ(X, U)
      (integralClosure Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U))) ≫
        (f.normalizationObjIso hU).inv) ≫
    ((f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom
      (actualGenericPointFieldAlgEquiv X U).mapIntegralClosure.toRingEquiv.toRingHom) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  ext a
  change (↑((actualGenericPointFieldAlgEquiv X U).mapIntegralClosure
      (algebraMap Γ(X, U) (integralClosure Γ(X, U)
        Γ(Spec X.functionField, f ⁻¹ᵁ U)) a)) : X.functionField) =
    ↑(algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField) a)
  exact congrArg Subtype.val
    ((actualGenericPointFieldAlgEquiv X U).mapIntegralClosure.commutes a)

/-- The finite normalization maps onto the original integral scheme. -/
theorem actualIntegralSchemeNormalizationMap_surjective
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    Surjective (actualIntegralSchemeNormalizationMap X) := by
  let f := actualIntegralSchemeGenericPoint X
  let ν := actualIntegralSchemeNormalizationMap X
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite p
  have hg : genericPoint X ∈ Set.range ν := by
    refine ⟨f.toNormalization (IsLocalRing.closedPoint X.functionField), ?_⟩
    change (f.toNormalization ≫ f.fromNormalization) (IsLocalRing.closedPoint X.functionField) = _
    rw [f.toNormalization_fromNormalization]
    exact X.fromSpecStalk_closedPoint
  have hC : IsClosed (Set.range ν) := ν.isClosedMap.isClosed_range
  have h := closure_minimal (Set.singleton_subset_iff.mpr hg) hC
  rw [(genericPoint_spec X).def] at h
  exact ⟨fun x ↦ h (Set.mem_univ x)⟩

set_option maxHeartbeats 1100000 in
-- For a stalk on the normalization, use the inverse image of an original affine chart.
/-- Every actual local ring of the original integral scheme's
normalization is integrally closed. -/
theorem actualIntegralSchemeNormalization_stalk_isIntegrallyClosed
    (X : Scheme.{0}) [IsIntegral X] (x : actualIntegralSchemeNormalization X) :
    IsIntegrallyClosed ((actualIntegralSchemeNormalization X).presheaf.stalk x) := by
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := ν x) (by simp)
  let V := ν ⁻¹ᵁ U
  let xV : V := ⟨x, hx⟩
  let _ : Nonempty U := ⟨ν x, hx⟩
  let _ : Nonempty V := ⟨xV⟩
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsIntegrallyClosed (integralClosure A X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let _ : IsIntegrallyClosed Γ(N, V) :=
    IsIntegrallyClosed.of_equiv
      (actualIntegralSchemeNormalization_affineSectionsIso X U hU).symm.commRingCatIsoToRingEquiv
  let hV : IsAffineOpen V := hU.preimage ν
  let p := (hV.primeIdealOf xV).asIdeal
  let _ : Algebra Γ(N, V) (N.presheaf.stalk x) := (N.presheaf.germ V x xV.property).hom.toAlgebra
  let _ : IsLocalization p.primeCompl (N.presheaf.stalk x) := hV.isLocalization_stalk xV
  refine isIntegrallyClosed_of_isLocalization _ p.primeCompl ?_
  intro a ha
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h ↦ ha (h ▸ p.zero_mem))

end WP.AlgebraicGeometry.MarkedCurves
