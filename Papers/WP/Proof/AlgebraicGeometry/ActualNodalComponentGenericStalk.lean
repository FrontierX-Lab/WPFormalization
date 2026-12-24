import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralSchemeNormalizationGenericStalk
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension

/-! Normalizing an actual irreducible closed component of a reduced
curve preserves the true original generic stalk of that component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original reduced closed irreducible component has the same
genuine generic stalk as the original reduced ambient scheme there. -/
theorem actualReducedClosedComponent_genericStalk_isIso
    {X A : Scheme.{0}} [IsReduced X] [IsIntegral A] (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    IsIso (i.stalkMap (genericPoint A)) := by
  let η := genericPoint A
  have hGen : IsGenericPoint (i η) (Set.range i) := by
    have h := (genericPoint_spec A).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h
  let _ : IsSimpleRing (X.presheaf.stalk (i η)) :=
    (isSimpleRing_iff_isField _).mpr
      (isField_stalk_of_closure_mem_irreducibleComponents X _ (hGen.def.symm ▸ hI))
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(i.stalkMap η).hom.injective, i.stalkMap_surjective η⟩

/-- The normalization of the original reduced closed component maps to
the original reduced scheme by an isomorphism on its generic stalk. -/
theorem actualNormalizedClosedComponent_genericStalk_isIso
    {X A : Scheme.{0}} [IsReduced X] [IsReduced A] (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    IsIso ((actualIntegralSchemeNormalizationMap A ≫ i).stalkMap
      (genericPoint (actualIntegralSchemeNormalization A))) := by
  intro hA
  let _ : IsIntegral A := hA
  let N := actualIntegralSchemeNormalization A
  let ν := actualIntegralSchemeNormalizationMap A
  let f := actualIntegralSchemeGenericPoint A
  have hν : ν (genericPoint N) = genericPoint A := by
    rw [← actualIntegralSchemeNormalization_toNormalization_closedPoint A]
    change (f.toNormalization ≫ f.fromNormalization) (IsLocalRing.closedPoint A.functionField) = _
    rw [f.toNormalization_fromNormalization]
    exact A.fromSpecStalk_closedPoint
  let _ : IsIso (ν.stalkMap (genericPoint N)) :=
    actualIntegralSchemeNormalizationMap_genericStalk_isIso A
  let _ : IsIso (i.stalkMap (ν (genericPoint N))) := by
    rw [hν]
    exact actualReducedClosedComponent_genericStalk_isIso i hI
  change IsIso ((ν ≫ i).stalkMap (genericPoint N))
  rw [Scheme.Hom.stalkMap_comp]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
