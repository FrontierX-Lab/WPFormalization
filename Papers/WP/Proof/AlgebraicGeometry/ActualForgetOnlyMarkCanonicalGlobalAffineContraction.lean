import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineDiagram
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineBasisSchemeGluing
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! Glue the original affine canonical images and the original contraction morphisms
over the affine basis of the base scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev J := S.affineOpens
private abbrev T := actualForgetOnlyMarkCanonicalAffineDiagram s F h
private abbrev q := actualForgetOnlyMarkCanonicalAffineProjection F
private abbrev c := actualForgetOnlyMarkCanonicalAffineComparison s F h

private def toBase : T s F h ⟶ (Functor.const (J (S := S))).obj S where
  app i := q F i ≫ i.property.fromSpec
  naturality {i j} f := by
    change (T s F h).map f ≫ q F j ≫ j.property.fromSpec =
      (q F i ≫ i.property.fromSpec) ≫ 𝟙 S
    rw [Category.comp_id, ← Category.assoc,
      (actualForgetOnlyMarkCanonicalAffineDiagram_cartesian s F h f).w,
      Category.assoc, stableAffineOpenBaseMap_fromSpec]

private instance {i j : J (S := S)} (f : i ⟶ j) : IsOpenImmersion ((T s F h).map f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualForgetOnlyMarkCanonicalAffineDiagram_cartesian s F h f).flip inferInstance

private theorem same_range {X Y : Scheme.{0}} {a b : X ⟶ Y}
    [IsOpenImmersion a] [IsOpenImmersion b] (e : a = b) : a.opensRange = b.opensRange := by
  subst b
  rfl

private theorem range_of_transition {i j : J (S := S)} (f : i ⟶ j) :
    ((T s F h).map f).opensRange = ((toBase s F h).app j) ⁻¹ᵁ i.val := by
  let H := actualForgetOnlyMarkCanonicalAffineDiagram_cartesian s F h f
  have hf : (stableAffineOpenBaseMap f).opensRange = (j.property.fromSpec) ⁻¹ᵁ i.val := by
    have hComp : IsPullback (stableAffineOpenBaseMap f) (𝟙 _) j.property.fromSpec
        i.property.fromSpec := by
      apply IsPullback.flip
      exact IsPullback.of_horiz_isIso_mono
        ⟨(Category.id_comp _).trans (stableAffineOpenBaseMap_fromSpec f).symm⟩
    rw [same_range hComp.isoPullback_hom_fst.symm,
      Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst, i.property.opensRange_fromSpec]
  rw [same_range H.isoPullback_hom_fst.symm,
      Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_pullbackFst, hf]
  rfl

private instance : ((T s F h) ⋙ Scheme.forget).IsLocallyDirected :=
  actualAffineBasisSchemeDiagram_isLocallyDirected (T s F h) (toBase s F h)
    (range_of_transition s F h)

/-- The actual affine canonical images glue to an original contraction scheme. -/
abbrev actualForgetOnlyMarkCanonicalAffineGlued := actualAffineBasisGluedScheme (T s F h)

/-- The projection of the glued family is induced by the original affine projections. -/
def actualForgetOnlyMarkCanonicalAffineGluedProjection :
    actualForgetOnlyMarkCanonicalAffineGlued s F h ⟶ S :=
  actualAffineBasisGluedProjection (T s F h) (toBase s F h)

/-- On every original base affine the glued family restricts to the original canonical image. -/
theorem actualForgetOnlyMarkCanonicalAffineGlued_cartesian (i : J (S := S)) :
    IsPullback (colimit.ι (T s F h) i) (q F i)
      (actualForgetOnlyMarkCanonicalAffineGluedProjection s F h) i.property.fromSpec :=
  actualAffineBasisGluedProjection_chart_isPullback (T s F h) (toBase s F h)
    (range_of_transition s F h) i (q F i) rfl

private abbrev C : F.prestable.curve.OpenCover :=
  S.directedAffineCover.pullback₁ F.prestable.projection

private def sourceToAffine (i : J (S := S)) :
    (C F).X i ⟶ (stableFamilyAffineOpen F i).prestable.curve :=
  pullback.lift (pullback.fst F.prestable.projection i.val.ι)
    (pullback.snd F.prestable.projection i.val.ι ≫ i.property.isoSpec.hom)
    (by rw [Category.assoc, i.property.isoSpec_hom_fromSpec]; exact pullback.condition)

omit [IsLocallyNoetherian S] in
@[reassoc]
private theorem sourceToAffine_total (i : J (S := S)) :
    sourceToAffine F i ≫ stableFamilyAffineOpenTotal F i = (C F).f i :=
  pullback.lift_fst _ _ _

omit [IsLocallyNoetherian S] in
private theorem sourceToAffine_natural {i j : J (S := S)} (f : i ⟶ j) :
    (C F).trans f ≫ sourceToAffine F j =
      sourceToAffine F i ≫ stableFamilyAffineOpenMap F f := by
  apply (cancel_mono (stableFamilyAffineOpenTotal F j)).mp
  rw [Category.assoc, Category.assoc, sourceToAffine_total, Scheme.Cover.trans_map,
    stableFamilyAffineOpenMap_total, sourceToAffine_total]

private def affineToSource (i : J (S := S)) :
    (stableFamilyAffineOpen F i).prestable.curve ⟶ (C F).X i :=
  pullback.lift (stableFamilyAffineOpenTotal F i)
    (pullback.snd F.prestable.projection (stableAffineOpenBase i) ≫ i.property.isoSpec.inv)
    (by
      change stableFamilyAffineOpenTotal F i ≫ F.prestable.projection =
        (pullback.snd F.prestable.projection (stableAffineOpenBase i) ≫
          i.property.isoSpec.inv) ≫ i.val.ι
      rw [Category.assoc, i.property.isoSpec_inv_ι]
      exact pullback.condition)

omit [IsLocallyNoetherian S] in
@[reassoc]
private theorem affineToSource_total (i : J (S := S)) :
    affineToSource F i ≫ (C F).f i = stableFamilyAffineOpenTotal F i :=
  pullback.lift_fst _ _ _

omit [IsLocallyNoetherian S] in
private theorem affineToSource_sourceToAffine (i : J (S := S)) :
    affineToSource F i ≫ sourceToAffine F i = 𝟙 _ := by
  apply (cancel_mono (stableFamilyAffineOpenTotal F i)).mp
  rw [Category.assoc, sourceToAffine_total, affineToSource_total, Category.id_comp]

set_option maxRecDepth 4100 in
set_option maxHeartbeats 5000000 in
-- Use the same compatibility proof both for gluing and for evaluating the glued map.
private theorem comparison_compatible {i j : J (S := S)} (f : i ⟶ j) :
    (C F).trans f ≫ sourceToAffine F j ≫ c s F h j ≫ colimit.ι (T s F h) j =
      sourceToAffine F i ≫ c s F h i ≫ colimit.ι (T s F h) i := by
  rw [← Category.assoc, sourceToAffine_natural, Category.assoc,
    ← actualForgetOnlyMarkCanonicalAffineDiagram_comparison_assoc]
  exact congrArg (fun z => sourceToAffine F i ≫ c s F h i ≫ z) (colimit.w (T s F h) f)

set_option maxRecDepth 4100 in
set_option maxHeartbeats 5000000 in
-- Glue the local contraction maps on the actual affine pullback cover of the source curve.
/-- The original curve maps to the glued scheme, extending its actual affine contractions. -/
def actualForgetOnlyMarkCanonicalAffineGluedComparison :
    F.prestable.curve ⟶ actualForgetOnlyMarkCanonicalAffineGlued s F h :=
  (C F).glueMorphismsOfLocallyDirected
    (fun i => sourceToAffine F i ≫ c s F h i ≫ colimit.ι (T s F h) i)
    (fun f => comparison_compatible s F h f)

private abbrev comparison := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev projection := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

@[reassoc]
private theorem comparison_source (i : J (S := S)) :
    (C F).f i ≫ comparison s F h =
      sourceToAffine F i ≫ c s F h i ≫ colimit.ι (T s F h) i := by
  exact (C F).map_glueMorphismsOfLocallyDirected
    (fun j => sourceToAffine F j ≫ c s F h j ≫ colimit.ι (T s F h) j)
    (fun f => comparison_compatible s F h f) i

/-- The global morphism recovers the actual canonical map on each original affine. -/
@[reassoc]
theorem actualForgetOnlyMarkCanonicalAffineGluedComparison_chart (i : J (S := S)) :
    stableFamilyAffineOpenTotal F i ≫ comparison s F h =
      c s F h i ≫ colimit.ι (T s F h) i := by
  rw [← affineToSource_total F i, Category.assoc, comparison_source,
    ← Category.assoc, affineToSource_sourceToAffine, Category.id_comp]

/-- The glued comparison is a morphism over the given base scheme. -/
theorem actualForgetOnlyMarkCanonicalAffineGluedComparison_over :
    comparison s F h ≫ projection s F h = F.prestable.projection := by
  apply (C F).hom_ext
  intro i
  have hc : c s F h i ≫ q F i =
      pullback.snd F.prestable.projection (stableAffineOpenBase i) :=
    (actualForgetOnlyMarkCanonicalAffineComparison_properties s F h i).2.2
  have chart : colimit.ι (T s F h) i ≫ projection s F h = q F i ≫ stableAffineOpenBase i :=
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i).w
  rw [comparison_source_assoc, chart, ← Category.assoc (c s F h i), hc,
    ← pullback.condition, sourceToAffine_total_assoc]

/-- The affine contraction is the Cartesian pullback of the glued contraction. -/
theorem actualForgetOnlyMarkCanonicalAffineGluedComparison_cartesian (i : J (S := S)) :
    IsPullback (stableFamilyAffineOpenTotal F i) (c s F h i)
      (comparison s F h) (colimit.ι (T s F h) i) := by
  have hc : c s F h i ≫ q F i =
      pullback.snd F.prestable.projection (stableAffineOpenBase i) :=
    (actualForgetOnlyMarkCanonicalAffineComparison_properties s F h i).2.2
  have outer : IsPullback (stableFamilyAffineOpenTotal F i) (c s F h i ≫ q F i)
      (comparison s F h ≫ projection s F h) (stableAffineOpenBase i) := by
    rw [hc, actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
    exact IsPullback.of_hasPullback _ _
  exact outer.of_bot (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i)
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i)

/-- A map out of the global image is determined by its composite with the original curve. -/
theorem actualForgetOnlyMarkCanonicalAffineGluedComparison_epi : Epi (comparison s F h) := by
  constructor
  intro Z u v he
  apply colimit.hom_ext
  intro i
  let _ : Epi (c s F h i) := actualForgetOnlyMarkCanonicalAffineComparison_epi s F h i
  apply (cancel_epi (c s F h i)).mp
  rw [← Category.assoc, ← Category.assoc,
    ← actualForgetOnlyMarkCanonicalAffineGluedComparison_chart, Category.assoc,
    Category.assoc, he]

private theorem comparison_property {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtTarget P]
    (hP : ∀ i, P (c s F h i)) : P (comparison s F h) := by
  refine IsZariskiLocalAtTarget.of_openCover
    (Scheme.IsLocallyDirected.openCover (T s F h)) ?_
  intro i
  change P (pullback.snd (comparison s F h) (colimit.ι (T s F h) i))
  let H := actualForgetOnlyMarkCanonicalAffineGluedComparison_cartesian s F h i
  rw [← P.cancel_left_of_respectsIso H.isoPullback.hom, H.isoPullback_hom_snd]
  exact hP i

/-- The original global contraction is proper and surjective. -/
theorem actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective :
    IsProper (comparison s F h) ∧ Surjective (comparison s F h) := by
  exact ⟨comparison_property s F h (P := @IsProper) fun i =>
      (actualForgetOnlyMarkCanonicalAffineComparison_properties s F h i).1,
    comparison_property s F h (P := @Surjective) fun i =>
      (actualForgetOnlyMarkCanonicalAffineComparison_properties s F h i).2.1⟩

/-- The image of the original proper curve is universally closed over its base. -/
theorem actualForgetOnlyMarkCanonicalAffineGluedProjection_universallyClosed :
    UniversallyClosed (projection s F h) := by
  let _ : Surjective (comparison s F h) :=
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective s F h).2
  let _ : IsProper (comparison s F h ≫ projection s F h) := by
    rw [actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
    exact F.prestable.proper
  exact UniversallyClosed.of_comp_surjective (comparison s F h) (projection s F h)

end WP.AlgebraicGeometry.MarkedCurves
