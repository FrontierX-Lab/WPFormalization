import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentGenericStalk
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct

/-! The generic stalk normalization is the actual disjoint union of the
normalizations of the original reduced closed components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev C (j : Fin (n + 1)) := actualReducedCurveComponent (e j)
private abbrev c (j : Fin (n + 1)) := actualReducedCurveComponentι (e j)

private theorem component_range (j : Fin (n + 1)) :
    Set.range (c e j) = (e j).val := by
  rw [c, actualReducedCurveComponentι, range_subschemeι]
  rfl

private theorem component_genericPoint (j : Fin (n + 1)) :
    IsGenericPoint (c e j (genericPoint (C e j))) (e j).val := by
  let i := c e j
  have h := (genericPoint_spec (C e j)).image i.continuous
  rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
  change IsGenericPoint _ (Set.range (c e j)) at h
  rw [component_range e j] at h
  exact h

private def indexGenericPoint (j : Fin (n + 1)) : genericPoints X :=
  ⟨c e j (genericPoint (C e j)), by
    change closure {c e j (genericPoint (C e j))} ∈ irreducibleComponents X
    rw [component_genericPoint e j]
    exact (e j).property⟩

private theorem indexGenericPoint_component (j : Fin (n + 1)) :
    genericPoints.component (indexGenericPoint e j) = e j :=
  Subtype.ext (component_genericPoint e j : _)

private def componentGenericEquiv : Fin (n + 1) ≃ genericPoints X :=
  Equiv.ofBijective (indexGenericPoint e) ⟨fun x y h ↦ e.injective (by
    rw [← indexGenericPoint_component e x, ← indexGenericPoint_component e y, h]), fun x ↦ by
    obtain ⟨j, hj⟩ := e.surjective (genericPoints.component x)
    exact ⟨j, genericPoints.component_injective ((indexGenericPoint_component e j).trans hj)⟩⟩

variable [IsReduced X]

private instance componentGenericStalkIso (j : Fin (n + 1)) :
    IsIso ((c e j).stalkMap (genericPoint (C e j))) :=
  actualReducedClosedComponent_genericStalk_isIso (c e j)
    ((component_range e j).symm ▸ (e j).property)

private abbrev originalGenericSource (j : Fin (n + 1)) := Spec (C e j).functionField

/-- The exact original generic component points agree with the genuine
generic points of the whole reduced original scheme. -/
def actualReducedCurveComponentGenericSourceIso :
    (∐ originalGenericSource e) ≅ ∐ actualGenericStalkSpec X :=
  Sigma.mapIso (fun j ↦ asIso (Spec.map ((c e j).stalkMap (genericPoint (C e j))))) ≪≫
    Sigma.reindex (componentGenericEquiv e) (actualGenericStalkSpec X)

set_option maxHeartbeats 1600000 in
-- The comparison fixes the literal original component and stalk morphisms.
/-- The identification of the original generic points is over the exact
original morphisms to the same curve. -/
theorem actualReducedCurveComponentGenericSourceIso_over :
    (actualReducedCurveComponentGenericSourceIso e).hom ≫ actualGenericStalkCoproductMap X =
      actualReducedCurveComponentGenericMap e := by
  let S := actualReducedCurveComponentGenericSourceIso e
  let A := originalGenericSource e
  let B := actualGenericStalkSpec X
  let g := actualGenericStalkCoproductMap X
  let f := actualReducedCurveComponentGenericMap e
  apply Sigma.hom_ext
  intro j
  have h : Sigma.ι A j ≫ S.hom = Spec.map ((c e j).stalkMap (genericPoint (C e j))) ≫
      Sigma.ι B (indexGenericPoint e j) := by
    simp only [S, actualReducedCurveComponentGenericSourceIso, Iso.trans_hom,
      Sigma.ι_mapIso_hom_assoc, asIso_hom]
    congr 1
    exact Sigma.ι_reindex_hom (componentGenericEquiv e) B j
  have hg : Sigma.ι B (indexGenericPoint e j) ≫ g =
      X.fromSpecStalk (c e j (genericPoint (C e j))) := Sigma.ι_comp_desc _ _
  have hf : Sigma.ι A j ≫ f = actualIntegralSchemeGenericPoint (C e j) ≫ c e j :=
    Sigma.ι_comp_desc _ _
  change Sigma.ι A j ≫ S.hom ≫ g = Sigma.ι A j ≫ f
  rw [← Category.assoc, h, hf, Category.assoc, hg]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk (c e j)

variable [IsNoetherian X]

private def originalNormalizationIso :
    (actualGenericStalkCoproductMap X).normalization ≅
      (actualReducedCurveComponentGenericMap e).normalization :=
  (actualRelativeNormalizationIso_of_sourceIso (actualReducedCurveComponentGenericMap e)
    (actualGenericStalkCoproductMap X) (actualReducedCurveComponentGenericSourceIso e)
    (actualReducedCurveComponentGenericSourceIso_over e)).symm

private theorem originalNormalizationIso_over :
    (originalNormalizationIso e).hom ≫ (actualReducedCurveComponentGenericMap e).fromNormalization =
      (actualGenericStalkCoproductMap X).fromNormalization := by
  let E := actualRelativeNormalizationIso_of_sourceIso (actualReducedCurveComponentGenericMap e)
    (actualGenericStalkCoproductMap X) (actualReducedCurveComponentGenericSourceIso e)
    (actualReducedCurveComponentGenericSourceIso_over e)
  have he : E.hom ≫ (actualGenericStalkCoproductMap X).fromNormalization =
      (actualReducedCurveComponentGenericMap e).fromNormalization :=
    actualRelativeNormalizationIso_of_sourceIso_over _ _ _ _
  change E.inv ≫ (actualReducedCurveComponentGenericMap e).fromNormalization = _
  rw [← he, Iso.inv_hom_id_assoc]

/-- The true original normalization in the generic stalks is the full
finite disjoint union of the original normalized reduced components. -/
def actualGenericStalkNormalization_componentsIso
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    (actualGenericStalkCoproductMap X).normalization ≅ actualReducedCurveComponentNormalization e :=
  originalNormalizationIso e ≪≫ actualReducedCurveNormalization_componentCoproductIso e p

/-- The component decomposition preserves the exact original normalized
projection over every component of the original curve. -/
theorem actualGenericStalkNormalization_componentsIso_over
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    (actualGenericStalkNormalization_componentsIso e p).hom ≫
      actualReducedCurveComponentNormalizationMap e =
        (actualGenericStalkCoproductMap X).fromNormalization := by
  simp only [actualGenericStalkNormalization_componentsIso, Iso.trans_hom, Category.assoc,
    actualReducedCurveNormalization_componentCoproductIso_over, originalNormalizationIso_over]

end WP.AlgebraicGeometry.MarkedCurves
