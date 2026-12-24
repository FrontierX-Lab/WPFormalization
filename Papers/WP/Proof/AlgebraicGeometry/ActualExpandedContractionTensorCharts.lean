import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorOpenPullback
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionFlatCech
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap

/-! The actual affine coordinate charts of the contraction after scalar change of the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)
private abbrev A := OriginalRing u v
private abbrev L := LeftChart v
private abbrev R := RightChart u
private abbrev O := LaurentPolynomial B

attribute [local instance] contractionCechChartRing contractionCechLeftAlgebra contractionCechRightAlgebra
  contractionCechOverlapAlgebra contractionCechLeftSMul contractionCechRightSMul contractionCechOverlapSMul
  contractionCechLeftModule contractionCechRightModule contractionCechOverlapModule

private abbrev jL := pushout.inl (overlapToNodalChart v false) (overlapToNodalChart u true)
private abbrev jR := pushout.inr (overlapToNodalChart v false) (overlapToNodalChart u true)
private abbrev jO := overlapToNodalChart v false ≫ jL u v

private theorem jL_ground :
    jL u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (algebraMap (A u v) (L v))) := by
  exact pushout.inl_desc _ _ _

private theorem jR_ground :
    jR u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (algebraMap (A u v) (R u))) := by
  exact pushout.inr_desc _ _ _

private theorem jO_ground :
    jO u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (algebraMap (A u v) (O (B := B)))) := by
  rw [Category.assoc, jL_ground, overlapToNodalChart, ← Spec.map_comp]
  rfl

variable (T : Type) [CommRing T] [Algebra (A u v) T]

private abbrev t := Spec.map (CommRingCat.ofHom (algebraMap (A u v) T))
private abbrev E := expandedEtaleChart u v (t u v T)
private abbrev pr := pullback.fst (contraction u v) (t u v T)

/-- The literal left affine tensor chart of the actual expanded source. -/
def expandedContractionTensorLeft : Spec (CommRingCat.of (T ⊗[A u v] L v)) ⟶ E u v T :=
  actualAffineTensorOpenPullback (contraction u v) (jL u v) (jL_ground u v)

/-- The literal right affine tensor chart of the actual expanded source. -/
def expandedContractionTensorRight : Spec (CommRingCat.of (T ⊗[A u v] R u)) ⟶ E u v T :=
  actualAffineTensorOpenPullback (contraction u v) (jR u v) (jR_ground u v)

/-- The literal overlap affine tensor chart of the actual expanded source. -/
def expandedContractionTensorOverlap : Spec (CommRingCat.of (T ⊗[A u v] O (B := B))) ⟶ E u v T :=
  actualAffineTensorOpenPullback (contraction u v) (jO u v) (jO_ground u v)

instance expandedContractionTensorLeft_isOpenImmersion : IsOpenImmersion (expandedContractionTensorLeft u v T) :=
  actualAffineTensorOpenPullback_isOpenImmersion _ _ _

instance expandedContractionTensorRight_isOpenImmersion : IsOpenImmersion (expandedContractionTensorRight u v T) :=
  actualAffineTensorOpenPullback_isOpenImmersion _ _ _

instance expandedContractionTensorOverlap_isOpenImmersion : IsOpenImmersion (expandedContractionTensorOverlap u v T) :=
  actualAffineTensorOpenPullback_isOpenImmersion _ _ _

/-- The left actual affine tensor chart retains its scalar coefficient map. -/
theorem expandedContractionTensorLeft_toBase :
    expandedContractionTensorLeft u v T ≫ expandedEtaleChart_toOriginal u v (t u v T) =
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A u v] L v))) :=
  actualAffineTensorOpenPullback_snd _ _ _

/-- The right actual affine tensor chart retains its scalar coefficient map. -/
theorem expandedContractionTensorRight_toBase :
    expandedContractionTensorRight u v T ≫ expandedEtaleChart_toOriginal u v (t u v T) =
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A u v] R u))) :=
  actualAffineTensorOpenPullback_snd _ _ _

/-- The two genuine tensor affine charts cover the actual contracted source. -/
theorem expandedContractionTensorCharts_cover :
    (expandedContractionTensorLeft u v T).opensRange ⊔ (expandedContractionTensorRight u v T).opensRange = ⊤ := by
  have hL := actualAffineTensorOpenPullback_opensRange (T := T) (contraction u v) (jL u v) (jL_ground u v)
  have hR := actualAffineTensorOpenPullback_opensRange (T := T) (contraction u v) (jR u v) (jR_ground u v)
  change (expandedContractionTensorLeft u v T).opensRange = pr u v T ⁻¹ᵁ (jL u v).opensRange at hL
  change (expandedContractionTensorRight u v T).opensRange = pr u v T ⁻¹ᵁ (jR u v).opensRange at hR
  rw [hL, hR, ← Scheme.Hom.preimage_sup]
  have h : (jL u v).opensRange ⊔ (jR u v).opensRange = ⊤ := by
    apply top_unique
    intro x _
    let cover := pushoutTwoChartCover (overlapToNodalChart v false) (overlapToNodalChart u true)
    obtain ⟨b, y, hy⟩ := cover.exists_eq x
    change Bool at b
    cases b
    · exact (show (jL u v).opensRange ≤ _ from le_sup_left) ⟨y, hy⟩
    · exact (show (jR u v).opensRange ≤ _ from le_sup_right) ⟨y, hy⟩
  rw [h]
  rfl

/-- The actual overlap is the intersection of the two actual tensor chart ranges. -/
theorem expandedContractionTensorOverlap_range :
    (expandedContractionTensorOverlap u v T).opensRange =
      (expandedContractionTensorLeft u v T).opensRange ⊓ (expandedContractionTensorRight u v T).opensRange := by
  have hL := actualAffineTensorOpenPullback_opensRange (T := T) (contraction u v) (jL u v) (jL_ground u v)
  have hR := actualAffineTensorOpenPullback_opensRange (T := T) (contraction u v) (jR u v) (jR_ground u v)
  have hO := actualAffineTensorOpenPullback_opensRange (T := T) (contraction u v) (jO u v) (jO_ground u v)
  change (expandedContractionTensorLeft u v T).opensRange = pr u v T ⁻¹ᵁ (jL u v).opensRange at hL
  change (expandedContractionTensorRight u v T).opensRange = pr u v T ⁻¹ᵁ (jR u v).opensRange at hR
  change (expandedContractionTensorOverlap u v T).opensRange = pr u v T ⁻¹ᵁ (jO u v).opensRange at hO
  rw [hL, hR, hO, ← Scheme.Hom.preimage_inf]
  congr 1
  change ((overlapToNodalChart v false) ≫ jL u v).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  have h := pushoutLeft_preimage_right (overlapToNodalChart v false) (overlapToNodalChart u true)
  change (jL u v) ⁻¹ᵁ (jR u v).opensRange = (overlapToNodalChart v false).opensRange at h
  rw [← h, Scheme.Hom.image_preimage_eq_opensRange_inf]

private def leftOverOriginal : L v →ₐ[A u v] O (B := B) :=
  { toRingHom := (leftOverlap v).toRingHom, commutes' := fun _ => rfl }

private def rightOverOriginal : R u →ₐ[A u v] O (B := B) :=
  { toRingHom := (rightOverlap u).toRingHom,
    commutes' := fun x => (AlgHom.congr_fun (contract_agrees_on_overlap u v) x).symm }

/-- The actual left overlap map is the literal left tensor restriction. -/
theorem expandedContractionTensorOverlap_left :
    Spec.map (CommRingCat.ofHom (contractionCechLeftTensorRestriction u v T).toRingHom) ≫
      expandedContractionTensorLeft u v T = expandedContractionTensorOverlap u v T := by
  exact actualAffineTensorOpenPullback_naturality (contraction u v) (jL u v) (jL_ground u v)
    (leftOverOriginal u v) (jO u v) (jO_ground u v) rfl

/-- The actual right overlap map is the literal right tensor restriction. -/
theorem expandedContractionTensorOverlap_right :
    Spec.map (CommRingCat.ofHom (contractionCechRightTensorRestriction u v T).toRingHom) ≫
      expandedContractionTensorRight u v T = expandedContractionTensorOverlap u v T := by
  exact actualAffineTensorOpenPullback_naturality (contraction u v) (jR u v) (jR_ground u v)
    (rightOverOriginal u v) (jO u v) (jO_ground u v) (by
      change overlapToNodalChart u true ≫ jR u v = overlapToNodalChart v false ≫ jL u v
      exact (pushout.condition (f := overlapToNodalChart v false) (g := overlapToNodalChart u true)).symm)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
