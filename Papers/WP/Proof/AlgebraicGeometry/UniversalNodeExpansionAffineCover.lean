import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme

/-! The two actual affine charts cover the expanded node and agree on their original overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

/-- The original Laurent overlap as an open of either actual expansion chart. -/
abbrev expandedNodeOverlapToChart (h : B) (right : Bool) :
    Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing B h)) :=
  Spec.map (CommRingCat.ofHom (overlapMap h right).toRingHom)

private theorem expandedNodeOverlap_factor (h : B) (right : Bool) :
    expandedNodeOverlapToChart h right =
      Spec.map (CommRingCat.ofHom (branchLocalizationIso h right).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (NodeTensor.CoordinateRing B h) (BranchLocalization h right))) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (branchLocalizationIso_toAlgHom_comp h right).symm)

instance (h : B) (right : Bool) : IsOpenImmersion (expandedNodeOverlapToChart h right) := by
  rw [expandedNodeOverlap_factor]
  let : IsIso (Spec.map (CommRingCat.ofHom (branchLocalizationIso h right).toRingHom)) :=
    isIso_SpecMap_iff.mpr (branchLocalizationIso h right).bijective
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (NodeTensor.CoordinateRing B h) (BranchLocalization h right)))) :=
    IsOpenImmersion.of_isLocalization (branchCoordinate h right)
  infer_instance

/-- The left affine chart inclusion is the original pushout leg of the expanded curve. -/
abbrev expandedNodeLeftChart : Spec (CommRingCat.of (LeftChart v)) ⟶ expandedCurve u v :=
  pushout.inl (expandedNodeOverlapToChart v false) (expandedNodeOverlapToChart u true)

/-- The right affine chart inclusion is the original pushout leg of the expanded curve. -/
abbrev expandedNodeRightChart : Spec (CommRingCat.of (RightChart u)) ⟶ expandedCurve u v :=
  pushout.inr (expandedNodeOverlapToChart v false) (expandedNodeOverlapToChart u true)

theorem expandedNodeCharts_overlap :
    expandedNodeOverlapToChart v false ≫ expandedNodeLeftChart u v =
      expandedNodeOverlapToChart u true ≫ expandedNodeRightChart u v :=
  pushout.condition

theorem expandedNodeLeftChart_contract :
    expandedNodeLeftChart u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (contractLeft u v).toRingHom) :=
  pushout.inl_desc _ _ _

theorem expandedNodeRightChart_contract :
    expandedNodeRightChart u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (contractRight u v).toRingHom) :=
  pushout.inr_desc _ _ _

/-- The actual overlap has exactly the principal open specified by its original affine coordinate. -/
theorem expandedNodeOverlapToChart_range (h : B) (right : Bool) :
    Set.range (expandedNodeOverlapToChart h right) =
      (PrimeSpectrum.basicOpen (branchCoordinate h right) : Set (PrimeSpectrum (NodeTensor.CoordinateRing B h))) := by
  rw [expandedNodeOverlap_factor]
  let i := Spec.map (CommRingCat.ofHom (branchLocalizationIso h right).toRingHom)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (NodeTensor.CoordinateRing B h) (BranchLocalization h right)))
  let : IsIso i := isIso_SpecMap_iff.mpr (branchLocalizationIso h right).bijective
  let : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (branchCoordinate h right)
  change Set.range (i ≫ j) = _
  rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange]
  exact PrimeSpectrum.localization_away_comap_range _ _

/-- Every actual expanded point lies in one of the two original affine charts. -/
theorem expandedNodeCharts_cover (x : expandedCurve u v) :
    x ∈ Set.range (expandedNodeLeftChart u v) ∨ x ∈ Set.range (expandedNodeRightChart u v) := by
  let O := span (expandedNodeOverlapToChart v false) (expandedNodeOverlapToChart u true)
  let 𝒰 : (expandedCurve u v).OpenCover := Scheme.IsLocallyDirected.openCover O
  obtain ⟨i, a, ha⟩ := 𝒰.exists_eq x
  match i with
  | WalkingSpan.zero =>
    left
    refine ⟨expandedNodeOverlapToChart v false a, ?_⟩
    change (expandedNodeOverlapToChart v false ≫ expandedNodeLeftChart u v) a = _
    exact congrArg (fun m : O.obj WalkingSpan.zero ⟶ expandedCurve u v => m a)
      (colimit.w O WalkingSpan.Hom.fst) |>.trans ha
  | WalkingSpan.left => exact Or.inl ⟨a, ha⟩
  | WalkingSpan.right => exact Or.inr ⟨a, ha⟩

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
