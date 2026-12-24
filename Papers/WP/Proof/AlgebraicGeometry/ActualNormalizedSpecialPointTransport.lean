import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNormalizedComponentSpecialPointBound

/-! Original component lifts of a marked automorphism transport the actual
special points on the normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem smoothAt_image_of_overIso {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (b : X ≅ X)
    (hb : b.hom ≫ q = q) {x : X} (hs : SmoothAt q x) : SmoothAt q (b.hom x) := by
  obtain ⟨U, u, hu, y, hy, hSm⟩ := hs
  let : IsOpenImmersion u := hu
  refine ⟨U, u ≫ b.hom, inferInstance, y, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hy]
  · simpa only [Category.assoc, hb] using hSm

private theorem singularRange_image_of_overIso {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (b : X ≅ X) (hb : b.hom ≫ q = q)
    {x : X} (hx : x ∈ Set.range (actualNodalSingularι q)) :
    b.hom x ∈ Set.range (actualNodalSingularι q) := by
  rw [actualNodalSingularι_range] at hx ⊢
  intro hs
  have hb' : b.inv ≫ q = q := calc
    b.inv ≫ q = b.inv ≫ b.hom ≫ q := congrArg (b.inv ≫ ·) hb.symm
    _ = q := by rw [Iso.inv_hom_id_assoc]
  have hy := smoothAt_image_of_overIso q b.symm hb' hs
  apply hx
  change SmoothAt q ((b.hom ≫ b.inv) x) at hy
  rw [b.hom_inv_id] at hy
  exact hy

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {n m : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))
  {i j : Fin (n + 1)} (a : MarkedFamilyIso q q s s)

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev ιN (i : Fin (n + 1)) := Sigma.ι (N e) i
private abbrev ν := actualReducedCurveComponentNormalizationMap e
private abbrev v (i : Fin (n + 1)) := ιN e i ≫ ν e
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev d := actualNodalSingularι q
private abbrev D := actualGenericStalkNormalization_componentsIso e q
private abbrev intoN := pullback.fst (f (X := X)) (d q) ≫ (D q e).hom

private theorem conductor_projection :
    intoN q e ≫ ν e = pullback.snd (f (X := X)) (d q) ≫ d q := by
  rw [intoN, Category.assoc, actualGenericStalkNormalization_componentsIso_over, pullback.condition]

set_option maxHeartbeats 1450000 in
-- All field-point factorizations here use the literal normalization and singular closed immersion.
/-- A component lift takes the original marked points and the actual
conductor branches to the special points on the target component. -/
theorem originalNormalizedSpecialPoints_mapsTo_of_transport
    (b : N e i ⟶ N e j) (hb : b ≫ v e j = v e i ≫ a.iso.hom) :
    Set.MapsTo (fun t => t ≫ b) (originalNormalizedSpecialPoints q e s i)
      (originalNormalizedSpecialPoints q e s j) := by
  intro t ht
  have hMap : (t ≫ b) ≫ v e j = (t ≫ v e i) ≫ a.iso.hom := by
    simp only [Category.assoc, hb]
  have hOver : (t ≫ b) ≫ v e j ≫ q = 𝟙 _ := by
    rw [← Category.assoc, hMap, Category.assoc, a.hom_over]
    exact ht.1
  refine ⟨hOver, ?_⟩
  rcases ht.2 with ⟨w, hw⟩ | ⟨l, hl⟩
  · left
    let p := pullback.snd (f (X := X)) (d q)
    have hwX : t ≫ v e i = (w ≫ p) ≫ d q := by
      change t ≫ ιN e i ≫ ν e = (w ≫ p) ≫ d q
      rw [← Category.assoc, hw, Category.assoc, conductor_projection, ← Category.assoc]
    have hRange : Set.range ((t ≫ b) ≫ v e j) ⊆ Set.range (d q) := by
      rintro _ ⟨x, rfl⟩
      rw [hMap, Scheme.Hom.comp_apply]
      apply singularRange_image_of_overIso q a.iso a.hom_over
      refine ⟨(w ≫ p) x, ?_⟩
      rewrite [hwX]
      rfl
    let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    let : IsClosedImmersion ((t ≫ b) ≫ v e j) :=
      isClosedImmersion_of_comp_eq_id q _ (by simpa only [Category.assoc] using hOver)
    obtain ⟨k, hk⟩ := reducedClosedImmersion_exists_lift_of_range_subset
      ((t ≫ b) ≫ v e j) (d q) hRange
    let r := (t ≫ b) ≫ ιN e j ≫ (D q e).inv
    have hD : (D q e).inv ≫ f = ν e := by
      have h : (D q e).hom ≫ ν e = f :=
        actualGenericStalkNormalization_componentsIso_over e q
      rw [← h, Iso.inv_hom_id_assoc]
    have hr : r ≫ f = k ≫ d q := by
      rw [hk]
      simp only [r, v, Category.assoc, hD]
    refine ⟨pullback.lift r k hr, ?_⟩
    change (t ≫ b) ≫ ιN e j = pullback.lift r k hr ≫ intoN q e
    rw [intoN, pullback.lift_fst_assoc]
    simp only [r, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · right
    exact ⟨l, hMap.trans ((congrArg (fun x => x ≫ a.iso.hom) hl).trans (a.marks l))⟩

/-- An actual component isomorphism over the original marked automorphism
gives a bijection on the actual special-point sets. -/
def originalNormalizedSpecialPointsEquiv_of_transport
    (b : N e i ≅ N e j) (hb : b.hom ≫ v e j = v e i ≫ a.iso.hom) :
    originalNormalizedSpecialPoints q e s i ≃ originalNormalizedSpecialPoints q e s j := by
  have h' := congrArg (fun x => b.inv ≫ x ≫ a.iso.inv) hb
  have hb' : b.inv ≫ v e i = v e j ≫ a.iso.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id]
      using h'.symm
  exact {
    toFun := fun t => ⟨t.val ≫ b.hom,
      originalNormalizedSpecialPoints_mapsTo_of_transport q e s a b.hom hb t.property⟩
    invFun := fun t => ⟨t.val ≫ b.inv,
      originalNormalizedSpecialPoints_mapsTo_of_transport q e s a.symm b.inv hb' t.property⟩
    left_inv := fun t =>
      Subtype.ext (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    right_inv := fun t =>
      Subtype.ext (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) }

end WP.AlgebraicGeometry.MarkedCurves
