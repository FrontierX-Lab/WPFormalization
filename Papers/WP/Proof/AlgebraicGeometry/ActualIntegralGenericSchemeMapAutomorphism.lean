import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralSchemeNormalizationGenericStalk
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! A map inducing the actual generic stalk isomorphism detects
automorphisms of an original integral separated scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem fromSpecStalk_transport {N : Scheme.{0}} {x y : N}
    (h : x = y) (he : Inseparable x y) :
    Spec.map (N.presheaf.stalkCongr he).inv ≫ N.fromSpecStalk y = N.fromSpecStalk x := by
  subst y
  simp

private theorem actualGenericPoint_factor_automorphism {N : Scheme.{0}} [IsIntegral N]
    (e : N ≅ N) :
    ∃ r : Spec N.functionField ⟶ Spec N.functionField,
      r ≫ actualIntegralSchemeGenericPoint N = actualIntegralSchemeGenericPoint N ≫ e.hom := by
  let η := genericPoint N
  let μ := actualIntegralSchemeGenericPoint N
  let a := μ ≫ e.hom
  have h : a (IsLocalRing.closedPoint N.functionField) = η := by
    change e.hom (N.fromSpecStalk η (IsLocalRing.closedPoint N.functionField)) = η
    rw [Scheme.fromSpecStalk_closedPoint]
    exact genericPoint_eq_of_isOpenImmersion e.hom
  have hc : Inseparable (a (IsLocalRing.closedPoint N.functionField)) η := by rw [h]
  let E := N.presheaf.stalkCongr hc
  let f := Scheme.stalkClosedPointTo a
  refine ⟨Spec.map (E.inv ≫ f), ?_⟩
  have hE : Spec.map E.inv ≫ μ =
      N.fromSpecStalk (a (IsLocalRing.closedPoint N.functionField)) := by
    exact fromSpecStalk_transport h hc
  change Spec.map (E.inv ≫ f) ≫ μ = a
  rw [Spec.map_comp, Category.assoc, hE, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

set_option maxHeartbeats 1100000 in
-- Precomposition by the true generic point determines morphisms to the original separated scheme.
/-- A morphism out of an integral scheme that is an isomorphism on its
generic stalk detects its original relative automorphisms. -/
theorem actualIntegralGenericSchemeMap_cancel_automorphisms
    {N X S : Scheme.{0}} [IsIntegral N] (p : N ⟶ S) [IsSeparated p] (ν : N ⟶ X)
    [IsIso (ν.stalkMap (genericPoint N))] (e d : N ≅ N)
    (he : e.hom ≫ p = p) (hd : d.hom ≫ p = p)
    (hComp : e.hom ≫ ν = d.hom ≫ ν) : e = d := by
  let μ := actualIntegralSchemeGenericPoint N
  let _ : Mono (μ ≫ ν) := by
    change Mono (N.fromSpecStalk (genericPoint N) ≫ ν)
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    infer_instance
  have hGen : genericPoint N ∈ Set.range μ :=
    ⟨IsLocalRing.closedPoint N.functionField, Scheme.fromSpecStalk_closedPoint⟩
  let _ : IsDominant μ := ⟨dense_iff_closure_eq.mpr (by
    have h := closure_mono (Set.singleton_subset_iff.mpr hGen)
    rw [(genericPoint_spec N).def] at h
    exact Set.Subset.antisymm (Set.subset_univ _) h)⟩
  let _ : IsSchemeTheoreticallyDominant μ := IsSchemeTheoreticallyDominant.of_isDominant μ
  obtain ⟨a, ha⟩ := actualGenericPoint_factor_automorphism e
  obtain ⟨b, hb⟩ := actualGenericPoint_factor_automorphism d
  have hAB : a = b := by
    apply (cancel_mono (μ ≫ ν)).mp
    rw [← Category.assoc, ← Category.assoc, ha, hb, Category.assoc, Category.assoc, hComp]
  apply Iso.ext
  apply actual_eq_of_schemeTheoreticallyDominant_over_isSeparated μ p e.hom d.hom
    (he.trans hd.symm)
  exact ha.symm.trans (hAB ▸ hb)

end WP.AlgebraicGeometry.MarkedCurves
