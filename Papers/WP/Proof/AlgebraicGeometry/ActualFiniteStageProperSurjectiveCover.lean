import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageUniversallyClosedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualScalarGluedAtlas

/-! Properness descends for a model once it has an actual proper
surjective modification embedded openly in a universally closed ambient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private instance {S T X Z : Scheme.{0}} (s : T ⟶ S)
    (p : Z ⟶ S) (q : X ⟶ S) (i : X ⟶ Z) [IsOpenImmersion i] (hi : i ≫ p = q) :
    IsOpenImmersion (actualScalarChartMap s p q i hi) :=
  MorphismProperty.of_isPullback (actualScalarChartMap_isPullback s p q i hi).flip inferInstance

private theorem actualScalarChartMap_range {S T X Z : Scheme.{0}} (s : T ⟶ S)
    (p : Z ⟶ S) (q : X ⟶ S) (i : X ⟶ Z) [IsOpenImmersion i] (hi : i ≫ p = q) :
    (actualScalarChartMap s p q i hi).opensRange = pullback.snd s p ⁻¹ᵁ i.opensRange := by
  let H := actualScalarChartMap_isPullback s p q i hi
  have h : H.isoPullback.hom ≫ pullback.fst (pullback.snd s p) i =
      actualScalarChartMap s p q i hi := H.isoPullback_hom_fst
  apply Opens.ext
  change Set.range (actualScalarChartMap s p q i hi) = _
  rw [← h]
  exact (congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.hom
    (pullback.fst (pullback.snd s p) i))).trans (IsOpenImmersion.range_pullbackFst i _)

/-- The two actual base-changed structure maps have the same morphism
properties under the isomorphism to the open image. -/
theorem actualScalarOpenAmbient_property_iff {S T X Z : Scheme.{0}} (s : T ⟶ S)
    (p : Z ⟶ S) (q : X ⟶ S) (i : X ⟶ Z) [IsOpenImmersion i] (hi : i ≫ p = q) :
    ∀ (P : MorphismProperty Scheme.{0}) [P.RespectsIso],
    P ((pullback.snd s p ⁻¹ᵁ i.opensRange).ι ≫ pullback.fst s p) ↔
      P (pullback.fst s q) := by
  intro P _
  let m := actualScalarChartMap s p q i hi
  let W := pullback.snd s p ⁻¹ᵁ i.opensRange
  have _ : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion (actualScalarChartMap s p q i hi))
  let e := IsOpenImmersion.isoOfRangeEq m W.ι (by
    rw [Scheme.Opens.range_ι]
    exact congrArg SetLike.coe (actualScalarChartMap_range s p q i hi))
  have he : e.hom ≫ (W.ι ≫ pullback.fst s p) = pullback.fst s q := by
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact actualScalarChartMap_fst s p q i hi
  change P (W.ι ≫ pullback.fst s p) ↔ P (pullback.fst s q)
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso P e.hom _).symm

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S X Y Z : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

include hq

/-- A proper surjective cover with a universally closed ambient
compactification makes properness of the original scalar extension
descend to a finite stage of its actual coefficient diagram. -/
theorem exists_actualFiniteStageProper_of_properSurjectiveOpenCover
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    [∀ i, QuasiCompact (t.app i)] [CompactSpace ↥c.pt]
    (hc : IsLimit c) (pX : X ⟶ S) [IsSeparated pX] [LocallyOfFiniteType pX]
    (f : Y ⟶ X) [Surjective f] [IsProper f] [CompactSpace Y]
    (i : Y ⟶ Z) [IsOpenImmersion i] (pZ : Z ⟶ S)
    [QuasiCompact pZ] [IsSeparated pZ] [UniversallyClosed pZ] (hi : i ≫ pZ = f ≫ pX)
    [IsProper (pullback.fst q pX)] :
    ∃ k : I, IsProper (pullback.fst (t.app k) pX) := by
  let pY := f ≫ pX
  let W := i.opensRange
  let b (k : I) := actualScalarChartMap (t.app k) pX pY f rfl
  let B := actualScalarChartMap q pX pY f rfl
  have _ : IsProper B :=
    MorphismProperty.of_isPullback (actualScalarChartMap_isPullback q pX pY f rfl).flip
      inferInstance
  have _ : IsProper (pullback.fst q pY) := by
    rw [← actualScalarChartMap_fst q pX pY f rfl]
    infer_instance
  have _ : UniversallyClosed ((pullback.snd q pZ ⁻¹ᵁ W).ι ≫ pullback.fst q pZ) :=
    (actualScalarOpenAmbient_property_iff q pZ pY i hi @UniversallyClosed).mpr
      inferInstance
  have hW : IsCompact (W : Set Z) := isCompact_range i.continuous
  obtain ⟨k, hk⟩ := exists_actualFiniteStageUniversallyClosedOpen D t c q hq pZ W hc hW
  have _ : UniversallyClosed (pullback.fst (t.app k) pY) :=
    (actualScalarOpenAmbient_property_iff (t.app k) pZ pY i hi @UniversallyClosed).mp hk
  have _ : Surjective (b k) :=
    MorphismProperty.of_isPullback (actualScalarChartMap_isPullback (t.app k) pX pY f rfl).flip
      inferInstance
  have _ : UniversallyClosed (b k ≫ pullback.fst (t.app k) pX) := by
    rw [show b k ≫ pullback.fst (t.app k) pX = pullback.fst (t.app k) pY from
      actualScalarChartMap_fst (t.app k) pX pY f rfl]
    infer_instance
  have _ : UniversallyClosed (pullback.fst (t.app k) pX) :=
    UniversallyClosed.of_comp_surjective (b k) _
  exact ⟨k, (isProper_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
