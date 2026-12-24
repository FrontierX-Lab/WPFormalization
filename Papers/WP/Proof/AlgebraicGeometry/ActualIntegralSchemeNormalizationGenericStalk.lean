import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFiniteTypeSchemeNormalization
import Mathlib.RingTheory.SimpleRing.Field

/-! The normalization compares the original function fields by the
actual stalk map at the original generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original function field point maps to the generic point of its
actual normalization. -/
theorem actualIntegralSchemeNormalization_toNormalization_closedPoint
    (X : Scheme.{0}) [IsIntegral X] :
    (actualIntegralSchemeGenericPoint X).toNormalization (IsLocalRing.closedPoint X.functionField) =
      genericPoint (actualIntegralSchemeNormalization X) := by
  let f := actualIntegralSchemeGenericPoint X
  let z := f.toNormalization (IsLocalRing.closedPoint X.functionField)
  have hRange : Set.range f.toNormalization = {z} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      have ha : (a : PrimeSpectrum X.functionField) = IsLocalRing.closedPoint X.functionField :=
        @Subsingleton.elim _ (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr
          (Field.toIsField X.functionField)) _ _
      exact Set.mem_singleton_iff.mpr (congrArg f.toNormalization ha)
    · exact Set.singleton_subset_iff.mpr ⟨_, rfl⟩
  have hZ : IsGenericPoint z (Set.univ : Set (actualIntegralSchemeNormalization X)) := by
    rw [isGenericPoint_def, ← hRange, f.toNormalization.denseRange.closure_range]
  exact hZ.eq (genericPoint_spec _)

/-- The original normalization's stalk morphism at its generic point is
an isomorphism of the actual original function fields. -/
theorem actualIntegralSchemeNormalizationMap_genericStalk_isIso
    (X : Scheme.{0}) [IsIntegral X] :
    IsIso ((actualIntegralSchemeNormalizationMap X).stalkMap
      (genericPoint (actualIntegralSchemeNormalization X))) := by
  let f := actualIntegralSchemeGenericPoint X
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  let t := f.toNormalization
  let z := t (IsLocalRing.closedPoint X.functionField)
  have hZ : z = genericPoint N := actualIntegralSchemeNormalization_toNormalization_closedPoint X
  have hSimple : IsSimpleRing (N.presheaf.stalk z) := by
    apply (isSimpleRing_iff_isField _).mpr
    rw [hZ]
    exact isField_stalk_of_closure_mem_irreducibleComponents N _
      (by simp [irreducibleComponents_eq_singleton])
  let _ : IsSimpleRing (f.normalization.presheaf.stalk
      (t (IsLocalRing.closedPoint X.functionField))) := hSimple
  let s := Scheme.stalkClosedPointTo t
  have hS : Function.Injective s := s.hom.injective
  have hF : IsIso (Scheme.stalkClosedPointTo (t ≫ ν)) := by
    change IsIso (Scheme.stalkClosedPointTo (f.toNormalization ≫ f.fromNormalization))
    rw [f.toNormalization_fromNormalization]
    change IsIso (Scheme.stalkClosedPointTo (X.fromSpecStalk (genericPoint X)))
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  have hComp : Function.Bijective (ν.stalkMap z ≫ s) := by
    change Function.Bijective (ν.stalkMap (t (IsLocalRing.closedPoint X.functionField)) ≫
      Scheme.stalkClosedPointTo t)
    rw [← Scheme.stalkClosedPointTo_comp]
    exact ConcreteCategory.bijective_of_isIso _
  have hHom : Function.Bijective (ν.stalkMap z) := by
    refine ⟨fun a b h ↦ hComp.injective (congrArg s h), fun c ↦ ?_⟩
    obtain ⟨a, ha⟩ := hComp.surjective (s c)
    exact ⟨a, hS ha⟩
  rw [← hZ]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hHom

end WP.AlgebraicGeometry.MarkedCurves
