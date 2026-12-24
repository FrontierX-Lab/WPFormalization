import Papers.WP.Proof.AlgebraicGeometry.ActualClutchRetract

/-! A retract of a curve cuts off a closed branch over its attaching section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open SepTree.Cutting
variable {S X Y Z : Scheme.{0}} {q : Y ⟶ S} {r : Z ⟶ S}
    {j : Y ⟶ Z} {f : Z ⟶ Y} {b : S ⟶ Y}

theorem section_lfp [IsAffine S] [LocallyOfFiniteType q] (hb : b ≫ q = 𝟙 _) :
    LocallyOfFinitePresentation b := by
  let _ : LocallyOfFinitePresentation (b ≫ q) := by rw [hb]; infer_instance
  apply HasRingHomProperty.iff_appLE.mpr
  intro U W h
  apply RingHom.FinitePresentation.of_comp_finiteType (q.appLE ⊤ U le_top).hom _
    (q.finiteType_appLE (isAffineOpen_top _) U.2 _)
  rw [← CommRingCat.hom_comp,Scheme.Hom.appLE_comp_appLE]
  exact (b ≫ q).finitePresentation_appLE (isAffineOpen_top _) W.2 _

theorem square (hj : j ≫ f = 𝟙 _) (b : S ⟶ Y) :
    ∃ a : S ⟶ pullback f b, a ≫ pullback.snd f b = 𝟙 _ ∧
      IsPullback a b (pullback.fst f b) j := by
  let a := pullback.lift (b ≫ j) (𝟙 S)
    (by rw [Category.assoc,hj,Category.comp_id,Category.id_comp] : (b ≫ j) ≫ f = 𝟙 _ ≫ b)
  have ha : a ≫ pullback.snd f b = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨a,ha,IsPullback.mk' (pullback.lift_fst _ _ _) ?_ ?_⟩
  · intro T u v h _
    simpa only [Category.assoc,ha,Category.comp_id] using congrArg
      (fun l : T ⟶ pullback f b => l ≫ pullback.snd f b) h
  · intro T u v h
    have he : u ≫ pullback.snd f b ≫ b = v := by
      rw [← pullback.condition,← Category.assoc,h,Category.assoc,hj,Category.comp_id]
    refine ⟨u ≫ pullback.snd f b,?_,(Category.assoc _ _ _).trans he⟩
    apply pullback.hom_ext
    · rw [Category.assoc,show a ≫ pullback.fst f b = b ≫ j from pullback.lift_fst _ _ _,
        ← Category.assoc,Category.assoc u,he,h]
    rw [Category.assoc,ha,Category.comp_id]

theorem retract [IsReduced Z] {i : X ⟶ Z} [IsClosedImmersion i] [IsClosedImmersion j]
    {p : X ⟶ S} {a : S ⟶ X} (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (hi : i ≫ r = p) (hj : j ≫ r = q) (hp : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) :
    ∃ u : Z ⟶ X, i ≫ u = 𝟙 _ ∧ j ≫ u = q ≫ a ∧ u ≫ p = r := by
  let H := pushout_of_cover hp hc
  have h : a ≫ 𝟙 X = b ≫ q ≫ a := by rw [← Category.assoc,hb,Category.id_comp,Category.comp_id]
  let u := H.desc (𝟙 _) (q ≫ a) h
  have hu : i ≫ u = 𝟙 _ := H.inl_desc _ _ _
  have hv : j ≫ u = q ≫ a := H.inr_desc _ _ _
  refine ⟨u,hu,hv,H.hom_ext ?_ ?_⟩
  · rw [← Category.assoc,hu,Category.id_comp,hi]
  · rw [← Category.assoc,hv,Category.assoc,ha,Category.comp_id,hj]

theorem geometric {i : X ⟶ Z} {p : X ⟶ S} {u : Z ⟶ X}
    (hi : i ≫ r = p) (hu : u ≫ p = r) (h : i ≫ u = 𝟙 _)
    [Flat r] [GeometricallyReduced r] [GeometricallyConnected r] :
    Flat p ∧ GeometricallyReduced p ∧ GeometricallyConnected p := by
  let _ : Flat (u ≫ p) := by rw [hu]; infer_instance
  have ht {T : Scheme.{0}} (y : T ⟶ S) : fibreMap y i hi ≫ fibreMap y u hu = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc,fibreMap_fst,← Category.assoc,fibreMap_fst,Category.assoc,h,
        Category.comp_id,Category.id_comp]
    rw [Category.assoc,fibreMap_snd,fibreMap_snd,Category.id_comp]
  refine ⟨flat p h, ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩, ⟨?_⟩⟩
  · intro K _ y
    let _ : IsReduced (pullback r y) := GeometricallyReduced.geometrically_isReduced y _ _
      (IsPullback.of_hasPullback _ _)
    exact reduced (ht y)
  · intro K _ y T v w hw
    let _ : ConnectedSpace ↥(pullback r y) :=
      GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
    exact hw.isoPullback.hom.homeomorph.connectedSpace_iff.mpr (connected (ht y))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
