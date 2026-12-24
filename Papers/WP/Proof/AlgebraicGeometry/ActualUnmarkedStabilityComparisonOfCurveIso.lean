import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationIsoLift
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeCoproductConnectedComponentIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentBranchEquivalence
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedNormalizedStabilityComparison

/-! The positive-degree case of forgetting the unique marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev comp {X : Scheme.{0}} {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))

private abbrev down {X : Scheme.{0}} {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)

private abbrev fieldMap {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ Spec (CommRingCat.of K)) (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i) ≫ p

private abbrev emptyMarks (K : Type) [Field K] (X : Scheme.{0}) :
    Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}
    [IsNoetherian X] [IsNoetherian Y] [IsReduced X] [IsReduced Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsProper q] {m n : ℕ}
    (e : Fin (m + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
    (a : X ≅ Y)

set_option maxHeartbeats 2400000 in
-- The normalization maps are compared as morphisms from their original scheme coproducts.
include p q in
private theorem liftComponentOfCurveIso (j : Fin (n + 1)) :
    ∃ i, ∃ b : comp e' j ≅ comp e i, b.hom ≫ down e i = down e' j ≫ a.inv := by
  let D := actualGenericStalkNormalization_componentsIso e p
  let D' := actualGenericStalkNormalization_componentsIso e' q
  let c := actualGenericStalkNormalizationIso_of_iso a.symm
  let w := D'.symm ≪≫ c ≪≫ D
  let u := actualReducedCurveComponentNormalizationMap e
  let u' := actualReducedCurveComponentNormalizationMap e'
  have hw : w.hom ≫ u = u' ≫ a.inv := by
    change (D'.inv ≫ c.hom ≫ D.hom) ≫ u = u' ≫ a.inv
    have h : D.hom ≫ u = (actualGenericStalkCoproductMap X).fromNormalization :=
      actualGenericStalkNormalization_componentsIso_over e p
    have h' : D'.hom ≫ u' = (actualGenericStalkCoproductMap Y).fromNormalization :=
      actualGenericStalkNormalization_componentsIso_over e' q
    have hc : c.hom ≫ (actualGenericStalkCoproductMap X).fromNormalization =
        (actualGenericStalkCoproductMap Y).fromNormalization ≫ a.inv :=
      actualGenericStalkNormalizationIso_of_iso_over a.symm
    rw [Category.assoc, Category.assoc, h, hc, ← h', Category.assoc D'.hom,
      Iso.inv_hom_id_assoc]
  let _ : ∀ i, ConnectedSpace (comp e i) := fun i => inferInstance
  let _ : ∀ j, ConnectedSpace (comp e' j) := fun j => inferInstance
  obtain ⟨i, b, hb⟩ := exists_actualSchemeCoproduct_componentIso (comp e') (comp e) w j
  have hi : Sigma.ι (comp e) i ≫ u = down e i := Sigma.ι_comp_desc _ _
  have hj : Sigma.ι (comp e') j ≫ u' = down e' j := Sigma.ι_comp_desc _ _
  refine ⟨i, b, ?_⟩
  rw [← hi, ← Category.assoc, hb, Category.assoc, hw, ← Category.assoc, hj]

set_option maxHeartbeats 3000000 in
-- Compute the branch correspondence, including both points over a self-node.
/-- Every target component has a normalized preimage with the same number of
branches. This comparison does not require any positivity on the other components. -/
theorem exists_actualNormalizedComponentOverCurveIso [IsAlgClosed K]
    (ha : a.hom ≫ q = p) (hp : AtWorstNodal p)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1) (j : Fin (n + 1)) :
    ∃ i, ∃ b : comp e i ≅ comp e' j,
      b.hom ≫ fieldMap q e' j = fieldMap p e i ∧
      Nat.card (originalNormalizedSpecialPoints p e (emptyMarks K X) i) =
        Nat.card (originalNormalizedSpecialPoints q e' (emptyMarks K Y) j) := by
  have hq := atWorstNodal_transport a q ha hp
  obtain ⟨i, b, hb⟩ := liftComponentOfCurveIso p q e e' a j
  have hInv : a.inv ≫ p = q := by rw [← ha, Iso.inv_hom_id_assoc]
  have hOver : b.inv ≫ down e' j = down e i ≫ a.hom := by
    apply (cancel_mono a.inv).mp
    rw [Category.assoc, ← hb, Iso.inv_hom_id_assoc, Category.assoc, a.hom_inv_id,
      Category.comp_id]
  refine ⟨i, b.symm, ?_, ?_⟩
  · have h : b.inv ≫ down e' j ≫ q = down e i ≫ p := by
      rw [← Category.assoc, hOver, Category.assoc, ha]
    have hL : down e' j ≫ q = fieldMap q e' j := Category.assoc _ _ _
    have hR : down e i ≫ p = fieldMap p e i := Category.assoc _ _ _
    rw [hL, hR] at h
    exact h
  · suffices H : ↥(originalNormalizedSpecialPoints q e' (emptyMarks K Y) j) ≃
        ↥(originalNormalizedSpecialPoints p e (emptyMarks K X) i) from
      (Nat.card_congr H).symm
    refine (actualUnmarkedBranchEquivNonSmooth q e' j hq hY).trans
      (Equiv.trans ?_ (actualUnmarkedBranchEquivNonSmooth p e i hp hX).symm)
    refine Equiv.subtypeEquiv b.hom.homeomorph.toEquiv ?_
    intro x
    change (¬ SmoothAt q (down e' j x)) ↔ ¬ SmoothAt p ((b.hom ≫ down e i) x)
    rw [hb]
    apply not_congr
    refine ⟨smoothAt_transport a.symm p hInv, fun h => ?_⟩
    have ht := smoothAt_transport a q ha h
    change SmoothAt q (((down e' j ≫ a.inv) ≫ a.hom) x) at ht
    rwa [Category.assoc, a.inv_hom_id, Category.comp_id] at ht

/-- An isomorphism on a geometric fibre preserves nodality and genus and gives
the component comparison for the unmarked curve. The component enumerations
are independent and the comparison includes self-nodes. -/
theorem actualUnmarkedStabilityComparison_of_curveIso [IsAlgClosed K]
    (ha : a.hom ≫ q = p) (hp : AtWorstNodal p)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (hPositive : ∀ i, 2 < 2 * Module.finrank K
      (nativeStructureCohomology (down e i ≫ p) 1) +
        Nat.card (originalNormalizedSpecialPoints p e (emptyMarks K X) i)) :
    AtWorstNodal q ∧ Module.finrank K (nativeStructureCohomology q 1) =
      Module.finrank K (nativeStructureCohomology p 1) ∧
      ActualUnmarkedNormalizedStabilityComparison p q e e' := by
  have hq := atWorstNodal_transport a q ha hp
  refine ⟨hq, (nativeStructureCohomologyIso p q a ha 1).finrank_eq, ?_⟩
  intro j
  obtain ⟨i, b, hb, hc⟩ := exists_actualNormalizedComponentOverCurveIso p q e e' a ha hp hX hY j
  refine ⟨i, ?_, b, hb, hc.le⟩
  have hMap : down e i ≫ p = fieldMap p e i := Category.assoc _ _ _
  have hi := hPositive i
  rw [hMap] at hi
  exact hi

variable {U V : Scheme.{0}} [IsNoetherian U] [IsNoetherian V] [IsReduced U] [IsReduced V]
    (r : U ⟶ Spec (CommRingCat.of K)) (t : V ⟶ Spec (CommRingCat.of K))
    [IsProper r] [IsProper t] {m' n' : ℕ}
    (d : Fin (m' + 1) ≃ IrreducibleComponent U) (d' : Fin (n' + 1) ≃ IrreducibleComponent V)

set_option maxHeartbeats 3200000 in
-- The source fibre and image fibre may have different affine presentations.
/-- Transport a genus and branch comparison along independent isomorphisms on
both curves. The original and replacement enumerations need not agree. -/
theorem actualUnmarkedStabilityComparison_transport [IsAlgClosed K]
    (u : U ≅ X) (v : Y ≅ V) (hu : u.hom ≫ p = r) (hv : v.hom ≫ t = q)
    (hr : AtWorstNodal r) (hq : AtWorstNodal q)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (hU : topologicalKrullDim U ≤ 1) (hV : topologicalKrullDim V ≤ 1)
    (hRank : Module.finrank K (nativeStructureCohomology q 1) =
      Module.finrank K (nativeStructureCohomology p 1))
    (H : ActualUnmarkedNormalizedStabilityComparison p q e e') :
    AtWorstNodal t ∧ Module.finrank K (nativeStructureCohomology t 1) =
      Module.finrank K (nativeStructureCohomology r 1) ∧
      ActualUnmarkedNormalizedStabilityComparison r t d d' := by
  refine ⟨atWorstNodal_transport v t hv hq,
    (nativeStructureCohomologyIso q t v hv 1).finrank_eq.trans
      (hRank.trans (nativeStructureCohomologyIso r p u hu 1).finrank_eq), ?_⟩
  intro j'
  obtain ⟨j, b, hb, cb⟩ := exists_actualNormalizedComponentOverCurveIso q t e' d' v hv hq hY hV j'
  obtain ⟨i, hi, f, hf, cf⟩ := H j
  obtain ⟨i', c, hc, cc⟩ := exists_actualNormalizedComponentOverCurveIso r p d e u hu hr hU hX i
  have hC := (nativeStructureCohomologyIso (fieldMap r d i') (fieldMap p e i) c hc 1).finrank_eq
  refine ⟨i', ?_, c ≪≫ f ≪≫ b, ?_, cc.le.trans (cf.trans cb.le)⟩
  · change 2 < 2 * Module.finrank K (nativeStructureCohomology (fieldMap p e i) 1) +
      Nat.card (originalNormalizedSpecialPoints p e (emptyMarks K X) i) at hi
    rw [hC, ← cc] at hi
    exact hi
  · change (c.hom ≫ f.hom ≫ b.hom) ≫ fieldMap t d' j' = fieldMap r d i'
    change f.hom ≫ fieldMap q e' j = fieldMap p e i at hf
    rw [Category.assoc, Category.assoc, hb, hf, hc]

end WP.AlgebraicGeometry.MarkedCurves
