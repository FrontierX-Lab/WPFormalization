import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Papers.WP.Proof.AlgebraicGeometry.CartesianSquareOpenCover
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutCartesian

/-! The actual expanded marked node commutes with affine coefficient base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

variable {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (s t : B)

private abbrev left (a : B) := overlapToNodalChart a false
private abbrev right (a : B) := overlapToNodalChart a true
private abbrev chartChange (a : B) :
    Spec (CommRingCat.of (CoordinateRing C (f a))) ⟶ Spec (CommRingCat.of (CoordinateRing B a)) :=
  Spec.map (CommRingCat.ofHom (R := CoordinateRing B a) (S := CoordinateRing C (f a)) (coefficientChange f a))

private theorem change_gluing :
    left (f t) ≫ chartChange f t ≫ pushout.inl (left t) (right s) =
      right (f s) ≫ chartChange f s ≫ pushout.inr (left t) (right s) := by
  rw [← Category.assoc, ← Category.assoc (right (f s)), ← (overlapCoefficientChange_isPullback f t false).w,
    ← (overlapCoefficientChange_isPullback f s true).w, Category.assoc, Category.assoc, pushout.condition]

/-- The comparison of actual expanded schemes, built from the original chart maps. -/
def expandedCoefficientChange : expandedCurve (f s) (f t) ⟶ expandedCurve s t :=
  pushout.desc (chartChange f t ≫ pushout.inl _ _) (chartChange f s ≫ pushout.inr _ _)
    (change_gluing f s t)

private theorem expandedCoefficientChange_left :
    pushout.inl (left (f t)) (right (f s)) ≫ expandedCoefficientChange f s t =
      chartChange f t ≫ pushout.inl (left t) (right s) := pushout.inl_desc _ _ _

private theorem expandedCoefficientChange_right :
    pushout.inr (left (f t)) (right (f s)) ≫ expandedCoefficientChange f s t =
      chartChange f s ≫ pushout.inr (left t) (right s) := pushout.inr_desc _ _ _

private theorem pushoutLeft_ground {A : Type} [CommRing A] (u v : A) :
    pushout.inl (left v) (right u) ≫ expandedProjection u v =
      Spec.map (CommRingCat.ofHom (S := CoordinateRing A v) (coefficientHom v)) := by
  simp only [expandedProjection, contraction, pushout.inl_desc_assoc, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (contractLeft u v).commutes)

private theorem pushoutRight_ground {A : Type} [CommRing A] (u v : A) :
    pushout.inr (left v) (right u) ≫ expandedProjection u v =
      Spec.map (CommRingCat.ofHom (S := CoordinateRing A u) (coefficientHom u)) := by
  simp only [expandedProjection, contraction, pushout.inr_desc_assoc, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (contractRight u v).commutes)

private theorem expandedCoefficientChange_ground :
    expandedCoefficientChange f s t ≫ expandedProjection s t =
      expandedProjection (f s) (f t) ≫ Spec.map (CommRingCat.ofHom f) := by
  apply pushout.hom_ext (f := left (f t)) (g := right (f s))
  · rw [← Category.assoc, expandedCoefficientChange_left, Category.assoc, pushoutLeft_ground,
      ← Category.assoc, pushoutLeft_ground]
    exact (coefficientChange_isPullback f t).w
  · rw [← Category.assoc, expandedCoefficientChange_right, Category.assoc, pushoutRight_ground,
      ← Category.assoc, pushoutRight_ground]
    exact (coefficientChange_isPullback f s).w

private theorem chartChange_preimage_overlap (a : B) (b : Bool) :
    chartChange f a ⁻¹ᵁ (overlapToNodalChart a b).opensRange = (overlapToNodalChart (f a) b).opensRange := by
  let h := (overlapCoefficientChange_isPullback f a b).flip
  let j := pullback.fst (chartChange f a) (overlapToNodalChart a b)
  have e : (h.isoPullback.hom ≫ j).opensRange = (overlapToNodalChart (f a) b).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun m : Spec (CommRingCat.of (LaurentPolynomial C)) ⟶
      Spec (CommRingCat.of (CoordinateRing C (f a))) => Set.range m) h.isoPullback_hom_fst
  exact (Scheme.Hom.opensRange_pullbackFst _ _).symm.trans
    ((Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom j).symm.trans e)

private theorem expandedCoefficientChange_chartSquares :
    IsPullback (chartChange f t) (pushout.inl (left (f t)) (right (f s)))
      (pushout.inl (left t) (right s)) (expandedCoefficientChange f s t) ∧
    IsPullback (chartChange f s) (pushout.inr (left (f t)) (right (f s)))
      (pushout.inr (left t) (right s)) (expandedCoefficientChange f s t) := by
  let l := left t
  let r := right s
  let : IsOpenImmersion (pushout.inl l r) := by
    change IsOpenImmersion (colimit.ι (span l r) WalkingSpan.left)
    infer_instance
  let : IsOpenImmersion (pushout.inr l r) := by
    change IsOpenImmersion (colimit.ι (span l r) WalkingSpan.right)
    infer_instance
  apply pushoutCharts_isPullback (left (f t)) (right (f s))
  · exact expandedCoefficientChange_left f s t
  · exact expandedCoefficientChange_right f s t
  · rw [pushoutLeft_preimage_right]
    exact chartChange_preimage_overlap f t false
  · rw [pushoutRight_preimage_left]
    exact chartChange_preimage_overlap f s true

private theorem restrictAlongChart {A X Y U S T : Scheme}
    {k : A ⟶ U} {i : A ⟶ X} {j : U ⟶ Y} {e : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T} {g : S ⟶ T}
    (h : IsPullback k i j e) (h' : IsPullback k (i ≫ p) (j ≫ q) g) :
    IsPullback (pullback.snd e j) (pullback.fst e j ≫ p) (j ≫ q) g := by
  let J := h.flip.isoPullback.symm ≪≫ h'.isoPullback
  have e₁ : J.hom ≫ pullback.fst (j ≫ q) g = pullback.snd e j := by
    dsimp only [J, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, h'.isoPullback_hom_fst, h.flip.isoPullback_inv_snd]
  have e₂ : J.hom ≫ pullback.snd (j ≫ q) g = pullback.fst e j ≫ p := by
    dsimp only [J, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, h'.isoPullback_hom_snd, ← Category.assoc, h.flip.isoPullback_inv_fst]
  exact IsPullback.of_iso_pullback ⟨by rw [← e₁, ← e₂, Category.assoc, Category.assoc, pullback.condition]⟩ J e₁ e₂

/-- The original marked expansion is Cartesian under every affine coefficient change. -/
theorem expandedCoefficientChange_isPullback :
    IsPullback (expandedCoefficientChange f s t) (expandedProjection (f s) (f t))
      (expandedProjection s t) (Spec.map (CommRingCat.ofHom f)) := by
  apply isPullback_of_openCover_upperRight ⟨expandedCoefficientChange_ground f s t⟩
    (pushoutTwoChartCover (left t) (right s))
  intro b
  change Bool at b
  cases b
  · apply restrictAlongChart (expandedCoefficientChange_chartSquares f s t).1
    rw [pushoutLeft_ground, pushoutLeft_ground]
    exact coefficientChange_isPullback f t
  · apply restrictAlongChart (expandedCoefficientChange_chartSquares f s t).2
    rw [pushoutRight_ground, pushoutRight_ground]
    exact coefficientChange_isPullback f s

/-- The contraction on the glued expansion is the actual base change of the original contraction. -/
theorem expandedCoefficientChange_contraction :
    expandedCoefficientChange f s t ≫ contraction s t = contraction (f s) (f t) ≫
      Spec.map (CommRingCat.ofHom (originalCoefficientChange f s t)) := by
  apply pushout.hom_ext (f := left (f t)) (g := right (f s))
  · rw [← Category.assoc, expandedCoefficientChange_left, Category.assoc]
    simp only [contraction, pushout.inl_desc, pushout.inl_desc_assoc, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (contractLeft_coefficientChange f s t).symm
  · rw [← Category.assoc, expandedCoefficientChange_right, Category.assoc]
    simp only [contraction, pushout.inr_desc, pushout.inr_desc_assoc, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (contractRight_coefficientChange f s t).symm

/-- The original contraction itself is Cartesian after every coefficient change. -/
theorem expandedCoefficientChange_contraction_isPullback :
    IsPullback (expandedCoefficientChange f s t) (contraction (f s) (f t)) (contraction s t)
      (Spec.map (CommRingCat.ofHom (originalCoefficientChange f s t))) :=
  (expandedCoefficientChange_isPullback f s t).of_bot
    (expandedCoefficientChange_contraction f s t) (originalCoefficientChange_isPullback f s t)

private theorem laurentMark_coefficientChange :
    (laurentMark C).toRingHom.comp (overlapCoefficientChange f) = f.comp (laurentMark B).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial B))
  apply Polynomial.ringHom_ext
  · intro b
    change laurentMark C (overlapCoefficientChange f (Polynomial.toLaurent (Polynomial.C b))) =
      f (laurentMark B (Polynomial.toLaurent (Polynomial.C b)))
    rw [Polynomial.toLaurent_C, overlapCoefficientChange_C]
    simp [laurentMark]
  · change laurentMark C (overlapCoefficientChange f (Polynomial.toLaurent Polynomial.X)) =
      f (laurentMark B (Polynomial.toLaurent Polynomial.X))
    rw [Polynomial.toLaurent_X, overlapCoefficientChange_T_one]
    simp [laurentMark]

private def laurentMarkMap (A : Type) [CommRing A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (LaurentPolynomial A)) :=
  Spec.map (CommRingCat.ofHom (laurentMark A).toRingHom)

/-- The section through the Laurent overlap is the actual coefficient base change of the section. -/
theorem expandedCoefficientChange_mark :
    expandedMark (f s) (f t) ≫ expandedCoefficientChange f s t =
      Spec.map (CommRingCat.ofHom f) ≫ expandedMark s t := by
  let m := Spec.map (CommRingCat.ofHom f)
  let k := Spec.map (CommRingCat.ofHom (overlapCoefficientChange f))
  have h : laurentMarkMap C ≫ k = m ≫ laurentMarkMap B := by
    dsimp only [laurentMarkMap, k, m]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (laurentMark_coefficientChange f)
  change (laurentMarkMap C ≫ (left (f t) ≫ pushout.inl (left (f t)) (right (f s)))) ≫
      expandedCoefficientChange f s t = m ≫ laurentMarkMap B ≫ left t ≫ pushout.inl (left t) (right s)
  simp only [Category.assoc, expandedCoefficientChange_left]
  rw [← Category.assoc (left (f t)) (chartChange f t), ← (overlapCoefficientChange_isPullback f t false).w,
    Category.assoc, ← Category.assoc (laurentMarkMap C), h, Category.assoc]

/-- The original Laurent overlap of the two expanded charts is Cartesian
under the literal coefficient map. -/
theorem expandedMarkChart_coefficientChange_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (overlapCoefficientChange f)))
      (expandedMarkChart (f s) (f t)) (expandedMarkChart s t) (expandedCoefficientChange f s t) :=
  (overlapCoefficientChange_isPullback f t false).paste_vert
    (expandedCoefficientChange_chartSquares f s t).1

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
