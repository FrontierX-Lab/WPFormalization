import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionAffineNeighbourhood

/-! The genuine affine restriction of the original section is a ring augmentation of the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
  (U : X.affineOpens) (h : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev B := Γ(Y, W σ U)

omit [IsClosedImmersion σ] in
/-- The original projection determines the coefficient algebra of the actual
curve affine over its original affine base. -/
abbrev actualAffineSectionAlgebra : Algebra (B σ U) (A U) :=
  (f.appLE (W σ U) U.val h).hom.toAlgebra

private theorem actualAffineSectionRingMap (hσ : σ ≫ f = 𝟙 Y) :
    f.appLE (W σ U) U.val h ≫ σ.app U.val = 𝟙 (B σ U) := by
  let hW := U.property.preimage σ
  have hp : Spec.map (σ.app U.val) ≫ U.property.fromSpec = hW.fromSpec ≫ σ := by
    rw [σ.app_eq_appLE]
    exact U.property.SpecMap_appLE_fromSpec σ hW le_rfl
  apply Spec.map_injective
  apply (cancel_mono hW.fromSpec).mp
  rw [Spec.map_comp, Spec.map_id, Category.id_comp, Category.assoc,
    hW.SpecMap_appLE_fromSpec f U.property h, ← Category.assoc, hp, Category.assoc, hσ, Category.comp_id]

/-- The literal original evaluation is an augmentation of the original
coefficient algebra induced by the original projection. -/
def actualAffineSectionAugmentation (hσ : σ ≫ f = 𝟙 Y) :
    letI := actualAffineSectionAlgebra f σ U h
    A U →ₐ[B σ U] B σ U := by
  letI := actualAffineSectionAlgebra f σ U h
  exact { (σ.app U.val).hom with
    commutes' := fun b => ConcreteCategory.congr_hom (actualAffineSectionRingMap f σ U h hσ) b }

/-- The augmentation has precisely the original ideal sheaf kernel on that affine curve. -/
theorem actualAffineSectionAugmentation_ker (hσ : σ ≫ f = 𝟙 Y) :
    letI := actualAffineSectionAlgebra f σ U h
    RingHom.ker (actualAffineSectionAugmentation f σ U h hσ).toRingHom = σ.ker.ideal U :=
  (σ.ker_apply U).symm

/-- The spectrum of the original affine augmentation is the actual closed mark. -/
theorem actualAffineSectionAugmentation_intoOriginal (hσ : σ ≫ f = 𝟙 Y) :
    letI := actualAffineSectionAlgebra f σ U h
    Spec.map (CommRingCat.ofHom (actualAffineSectionAugmentation f σ U h hσ).toRingHom) ≫
      U.property.fromSpec = (U.property.preimage σ).fromSpec ≫ σ := by
  change Spec.map (σ.app U.val) ≫ U.property.fromSpec = _
  rw [σ.app_eq_appLE]
  exact U.property.SpecMap_appLE_fromSpec σ (U.property.preimage σ) le_rfl

end WP.AlgebraicGeometry.MarkedCurves
