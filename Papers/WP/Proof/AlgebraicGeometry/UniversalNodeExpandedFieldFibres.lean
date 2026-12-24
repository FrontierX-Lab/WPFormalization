import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeChartGeometricFibres
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme

/-! The actual expanded node has nodal fibres over arbitrary affine coefficient points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

private theorem atWorstNodal_of_openCover {K : Type} [Field K] {X : Scheme}
    (q : X ⟶ Spec (CommRingCat.of K)) (𝒰 : X.OpenCover)
    (h : ∀ i, AtWorstNodal (𝒰.f i ≫ q)) : AtWorstNodal q := by
  intro x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  rcases h i y with ⟨U, j, hj, t, ht, hdim⟩ | ⟨N⟩
  · left
    refine ⟨U, j ≫ 𝒰.f i, inferInstance, t, ?_, ?_⟩
    · rw [Scheme.Hom.comp_apply, ht]
    · simpa only [Category.assoc] using hdim
  · right
    obtain ⟨N⟩ := N
    have := N.curveEtale
    have := N.nodeEtale
    exact ⟨{
      U := N.U
      toCurve := N.toCurve ≫ 𝒰.f i
      toNode := N.toNode
      point := N.point
      curve_point := by rw [Scheme.Hom.comp_apply, N.curve_point]
      origin_point := N.origin_point
      ground_square := by rw [Category.assoc]; exact N.ground_square
    }⟩

variable {B : Type} [CommRing B] (s t : B)

private abbrev left := overlapToNodalChart t false
private abbrev right := overlapToNodalChart s true

private def nodeChart (b : Bool) :=
  Spec (CommRingCat.of (CoordinateRing B (if b then s else t)))

private def nodeChartMap (b : Bool) : nodeChart s t b ⟶ expandedCurve s t := by
  cases b
  · exact pushout.inl (left t) (right s)
  · exact pushout.inr (left t) (right s)

private instance (b : Bool) : IsOpenImmersion (nodeChartMap s t b) := by
  cases b
  · change IsOpenImmersion (colimit.ι (span (left t) (right s)) WalkingSpan.left)
    infer_instance
  · change IsOpenImmersion (colimit.ι (span (left t) (right s)) WalkingSpan.right)
    infer_instance

private def expandedTwoChartCover : (expandedCurve s t).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (nodeChart s t) (nodeChartMap s t) (by
    intro z
    let cover := Scheme.IsLocallyDirected.openCover (span (left t) (right s))
    obtain ⟨j, x, hx⟩ := cover.exists_eq z
    change colimit.ι (span (left t) (right s)) j x = z at hx
    match j with
    | WalkingSpan.left => exact ⟨false, x, hx⟩
    | WalkingSpan.right => exact ⟨true, x, hx⟩
    | WalkingSpan.zero =>
      have h := colimit.w (span (left t) (right s)) WalkingSpan.Hom.fst
      change left t ≫ pushout.inl (left t) (right s) = _ at h
      rw [← h, Scheme.Hom.comp_apply] at hx
      exact ⟨false, left t x, hx⟩) (fun _ => inferInstance)

private theorem nodeChartMap_ground (b : Bool) :
    nodeChartMap s t b ≫ expandedProjection s t =
      Spec.map (CommRingCat.ofHom (S := CoordinateRing B (if b then s else t))
        (coefficientHom (if b then s else t))) := by
  cases b
  · change pushout.inl (left t) (right s) ≫ expandedProjection s t =
      Spec.map (CommRingCat.ofHom (S := CoordinateRing B t) (coefficientHom t))
    simp only [expandedProjection, contraction, pushout.inl_desc_assoc, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (contractLeft s t).commutes)
  · change pushout.inr (left t) (right s) ≫ expandedProjection s t =
      Spec.map (CommRingCat.ofHom (S := CoordinateRing B s) (coefficientHom s))
    simp only [expandedProjection, contraction, pushout.inr_desc_assoc, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (contractRight s t).commutes)

/-- Every actual Cartesian field fibre of the expanded node is at worst nodal. -/
theorem expandedProjection_fieldFibre_atWorstNodal {K : Type} [Field K] (f : B →+* K) :
    AtWorstNodal (pullback.snd (expandedProjection s t) (Spec.map (CommRingCat.ofHom f))) := by
  let p := expandedProjection s t
  let y := Spec.map (CommRingCat.ofHom f)
  let X := pullback p y
  let q : X ⟶ Spec (CommRingCat.of K) := pullback.snd p y
  let 𝒰 := expandedTwoChartCover s t
  let r : X ⟶ expandedCurve s t := pullback.fst p y
  apply atWorstNodal_of_openCover q (𝒰.pullback₁ r)
  intro i
  change Bool at i
  let h := (IsPullback.of_hasPullback r (𝒰.f i)).flip.paste_vert (IsPullback.of_hasPullback p y)
  let v := (𝒰.pullback₁ r).f i ≫ q
  let w := 𝒰.f i ≫ p
  have hw : AtWorstNodal (pullback.snd w y) := by
    change AtWorstNodal (pullback.snd (nodeChartMap s t i ≫ expandedProjection s t) _)
    rw [nodeChartMap_ground]
    exact chartGround_fieldFibre_atWorstNodal (if i then s else t) f
  have hv : h.isoPullback.inv ≫ v = pullback.snd w y := by
    calc
      _ = h.isoPullback.inv ≫ (h.isoPullback.hom ≫ pullback.snd w y) :=
        congrArg (h.isoPullback.inv ≫ ·) h.isoPullback_hom_snd.symm
      _ = _ := by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact atWorstNodal_transport h.isoPullback.symm v hv hw

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
