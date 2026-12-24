import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicDenseCanonicalInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase

/-! Naturality of the original inclusion of the canonical line into the
marked logarithmic line, including the precise coefficient identifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem map_comp {X : Scheme.{0}} {A B C D E F : X.Modules}
    (a : B ⟶ A) (b : C ⟶ B) (d : D ⟶ E) (e : E ⟶ F) :
    mapHom X A D a d ≫ mapHom X B E b e = mapHom X A D (b ≫ a) (d ≫ e) := by
  ext U φ
  let G := SheafOfModules.overFunctor X.ringCatSheaf U
  change G.map b ≫ (G.map a ≫ φ ≫ G.map d) ≫ G.map e =
    G.map (b ≫ a) ≫ φ ≫ G.map (d ≫ e)
  simp only [Functor.map_comp,Category.assoc]

private theorem eval_post {X : Scheme.{0}} {M N : X.Modules} (b : M ⟶ N) :
    mapHom X (unit X) M (𝟙 _) b ≫ (homUnitIso X N).hom = (homUnitIso X M).hom ≫ b := by
  ext U φ
  let G := SheafOfModules.overFunctor X.ringCatSheaf U
  change unitSectionEquiv X N U (G.map (𝟙 _) ≫ φ ≫ G.map b) = _
  rw [G.map_id,Category.id_comp]
  rfl

set_option maxHeartbeats 1300000 in
-- The first comparison is the canonical pullback of the internal Hom itself.
private theorem natural {X Y : Scheme.{0}} (f : X ⟶ Y) {I M : Y.Modules} {J N : X.Modules}
    (i : I ⟶ unit Y) (j : J ⟶ unit X) (u : (Scheme.Modules.pullback f).obj I ≅ J)
    (v : (Scheme.Modules.pullback f).obj M ≅ N)
    (hu : u.hom ≫ j = (Scheme.Modules.pullback f).map i ≫ (unitPullbackIso f).hom) :
    (Scheme.Modules.pullback f).map ((homUnitIso Y M).inv ≫ mapHom Y (unit Y) M i (𝟙 _)) ≫
      (comparison f I M ≫ (homIso X u v).hom) =
      v.hom ≫ (homUnitIso X N).inv ≫ mapHom X (unit X) N j (𝟙 _) := by
  let P := Scheme.Modules.pullback f
  have h : u.inv ≫ P.map i = j ≫ (unitPullbackIso f).inv := by
    apply (cancel_mono (unitPullbackIso f).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id,Category.comp_id,← hu,Iso.inv_hom_id_assoc]
  have ht : (homUnitIso X (P.obj M)).inv ≫ mapHom X (unit X) _ (𝟙 _) v.hom =
      v.hom ≫ (homUnitIso X N).inv := by
    apply (cancel_mono (homUnitIso X N).hom).mp
    rw [Category.assoc,eval_post,Iso.inv_hom_id_assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (P.map (mapHom Y (unit Y) M i (𝟙 _))),
    comparison_naturality, P.map_id, Category.assoc]
  change P.map (homUnitIso Y M).inv ≫ comparison f (unit Y) M ≫
    mapHom X (P.obj (unit Y)) (P.obj M) (P.map i) (𝟙 _) ≫
      mapHom X (P.obj I) (P.obj M) u.inv v.hom = _
  rw [map_comp, h, Category.id_comp, comparison_unit_eq]
  have hu' : P.map (homUnitIso Y M).inv ≫ (unitTransportIso f M).hom =
      (unitEvaluationIso f M).inv := by
    change (P.mapIso (homUnitIso Y M)).inv ≫ (P.mapIso (homUnitIso Y M)).hom ≫ _ = _
    exact (P.mapIso (homUnitIso Y M)).inv_hom_id_assoc _
  rw [← Category.assoc,hu',← Category.assoc v.hom,← ht]
  change ((homUnitIso X (P.obj M)).inv ≫
    mapHom X (unit X) (P.obj M) (unitPullbackIso f).hom (𝟙 _)) ≫ _ = _
  rw [Category.assoc, map_comp, Category.assoc j,Iso.inv_hom_id,Category.comp_id,
    Category.id_comp,Category.assoc,map_comp,Category.comp_id,Category.comp_id]

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (t : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

private abbrev M := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev i := actualStableMarkedLogarithmicTwist_inclusion F (M F)

/-- The inclusion of the original canonical line commutes with scalar extension
and with the canonical marking-divisor identification. -/
theorem actualMarkedLogarithmicInclusion_baseChange :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection t)).map (i F) ≫
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t).hom =
      (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t).hom ≫
        i (cartesianStableFamily F t) := by
  let _ := actualStableMarkingIdealModule_baseChangeMap_isIso F t
  let J := asIso (actualStableMarkingIdealModule_baseChangeMap F t)
  let v := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t
  let f := pullback.fst F.prestable.projection t
  let H := cartesianStableFamily F t
  have h := natural f (inclusion (actualStableMarkingDivisorIdeal F).subschemeι)
    (inclusion (actualStableMarkingDivisorIdeal H).subschemeι) J v
    (actualStableMarkingIdealModule_baseChangeMap_inclusion F t)
  change (Scheme.Modules.pullback f).map (i F) ≫
    ((comparison f (actualStableMarkingIdealModule F) (M F) ≫
      (homIso H.prestable.curve J (Iso.refl _)).hom) ≫
      (homIso H.prestable.curve (Iso.refl _) v).hom) = _
  rw [Category.assoc,homIso_comp_hom]
  rw [Iso.trans_refl,Iso.refl_trans]
  exact h

variable {F} {H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)

/-- Marked isomorphisms preserve the inclusion of the canonical differential
in the logarithmic line. -/
theorem actualMarkedLogarithmicInclusion_familyIso :
    (Scheme.Modules.pullback a.iso.hom).map (i F) ≫
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a).hom =
      (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) a).hom ≫ i H := by
  let J := actualStableMarkingIdealModule_familyIso (F := F) (H := H) a
  let v := actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) a
  exact natural a.iso.hom (inclusion (actualStableMarkingDivisorIdeal F).subschemeι)
    (inclusion (actualStableMarkingDivisorIdeal H).subschemeι) J v (beta_inclusion _ _ _ _ _)

end WP.AlgebraicGeometry.MarkedCurves
