import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleExceptionalComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Finiteness of a relative comparison from its action on the geometric
components that are collapsed by a further projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A map of a proper nodal curve can only fail to be finite by collapsing a
whole component. Here all coincidences are confined to one component and two
of its points are separated by the map. -/
theorem actualProper_isFinite_of_separates_component {X Y : Scheme.{0}} [IsReduced X]
    {K : Type} [Field K] [IsAlgClosed K] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (f : X ⟶ Y) [IsProper f] (A : IrreducibleComponent X)
    (hA : ∀ x y, f x = f y → x = y ∨ x ∈ A.val ∧ y ∈ A.val)
    {x y : X} (hx : x ∈ A.val) (hy : y ∈ A.val) (hne : f x ≠ f y) :
    IsFinite f := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let Z := actualReducedCurveComponent A
  let i := actualReducedCurveComponentι A
  let : IsReduced Z := vanishingIdeal_subscheme_isReduced _
  have hR : Set.range i = A.val := by
    rw [show i = actualReducedCurveComponentι A from rfl, actualReducedCurveComponentι,
      Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hC : Set.range i ∈ irreducibleComponents X := hR.symm ▸ A.property
  let : IsIntegral Z := actualReducedClosedComponent_isIntegral i hC
  let : NoetherianSpace ↥Z := i.isClosedEmbedding.isInducing.noetherianSpace
  have hd : topologicalKrullDim Z = 1 :=
    actualNodal_closedComponent_dimension_eq_one q F.nodal i hC
  obtain ⟨z,rfl⟩ : x ∈ Set.range i := hR.symm ▸ hx
  obtain ⟨w,rfl⟩ : y ∈ Set.range i := hR.symm ▸ hy
  let : IsFinite (i ≫ f) :=
    actualIntegralCurve_properNonconstant_isFinite (i ≫ f) hd.le (x := z) (x' := w) hne
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun t => by
    by_cases ht : f ⁻¹' {t} ⊆ A.val
    · apply (((i ≫ f).finite_preimage_singleton t).image i).subset
      intro a ha
      obtain ⟨b,rfl⟩ : a ∈ Set.range i := hR.symm ▸ ht ha
      exact ⟨b,ha,rfl⟩
    · obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp ht
      apply (Set.finite_singleton a).subset
      intro b hb
      exact ((hA b a ((Set.mem_singleton_iff.mp hb).trans
        (Set.mem_singleton_iff.mp ha).symm)).resolve_right fun h => ha' h.2)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- The finite geometric comparisons above the original base suffice.
The pointwise descent uses an algebraic closure at each point of the target. -/
theorem actualRelativeMap_isFinite_of_geometricBaseChange {X Y S : Scheme.{0}}
    {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ q = p)
    [IsProper p] [IsSeparated q]
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S)
      (m : pullback p s ⟶ pullback q s), m ≫ pullback.fst q s = pullback.fst p s ≫ f →
      m ≫ pullback.snd q s = pullback.snd p s → IsFinite m) : IsFinite f := by
  subst p
  let : IsProper f := IsProper.of_comp f q
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    let k := Y.residueField y
    let K := AlgebraicClosure k
    let u := Spec.algebraMap k K ≫ Y.fromSpecResidueField y
    let s := u ≫ q
    let j := pullback.lift u (𝟙 _) (show u ≫ q = 𝟙 _ ≫ s from (Category.id_comp _).symm)
    let m := actualBaseChangedRelativeMap f q s
    let : IsFinite m := H K s m (actualBaseChangedRelativeMap_fst f q s)
      (actualBaseChangedRelativeMap_snd f q s)
    let v := pullback.fst (f ≫ q) s
    let t := IsLocalRing.closedPoint K
    have hj : pullback.fst q s (j t) = y := by
      rw [← Scheme.Hom.comp_apply, show j ≫ pullback.fst q s = u from pullback.lift_fst _ _ _]
      exact Y.fromSpecResidueField_apply y (Spec.algebraMap k K t)
    have hr := Scheme.image_preimage_eq_of_isPullback
      (isPullback_actualBaseChangedRelativeMap f q s) ({j t} : Set ↥(pullback q s))
    rw [Set.image_singleton, hj] at hr
    exact hr ▸ (m.finite_preimage_singleton (j t)).image v
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WP.AlgebraicGeometry.MarkedCurves
