import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpansion
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Extracting the original marked nodal coordinates from a section of a relative affine node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (a : B)

private abbrev Q (c : B) := NodeTensor.CoordinateRing B c
private abbrev x (c : B) : Q c := Ideal.Quotient.mk (NodeTensor.equationIdeal B c) (innerX B)
private abbrev y (c : B) : Q c := Ideal.Quotient.mk (NodeTensor.equationIdeal B c) (outerY B)

/-- The standard relative affine nodal family `xy = a` over the actual coefficient scheme. -/
def relativeAffineNodeProjection : Spec (CommRingCat.of (Q a)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (NodeTensor.coefficientHom a))

variable {C : Scheme} (m : C ⟶ Spec (CommRingCat.of (Q a)))
  (σ : Spec (CommRingCat.of B) ⟶ C)

private def sectionEvaluation : Q a →+* B := (Spec.preimage (σ ≫ m)).hom

/-- The first coordinate of the actual lifted section in a standard relative nodal chart. -/
def relativeNodalMarkX : B := sectionEvaluation a m σ (x a)

/-- The second coordinate of the actual lifted section in a standard relative nodal chart. -/
def relativeNodalMarkY : B := sectionEvaluation a m σ (y a)

variable (hσ : σ ≫ m ≫ relativeAffineNodeProjection a = 𝟙 _)

include hσ in
private theorem sectionEvaluation_coeff (b : B) : sectionEvaluation a m σ (NodeTensor.coefficientHom a b) = b := by
  have h : Spec.map ((CommRingCat.ofHom (NodeTensor.coefficientHom a)) ≫ Spec.preimage (σ ≫ m)) = Spec.map (𝟙 _) := by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, Category.assoc]
    exact hσ
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) b

include hσ in
/-- The two evaluated coordinates recover exactly the original smoothing parameter. -/
theorem relativeNodalMark_product : relativeNodalMarkX a m σ * relativeNodalMarkY a m σ = a := by
  unfold relativeNodalMarkX relativeNodalMarkY
  rw [← map_mul, NodeTensor.coordinate_relation]
  exact sectionEvaluation_coeff a m σ hσ a

private def parameterEquiv {a b : B} (h : a = b) : Q a ≃ₐ[B] Q b :=
  h ▸ AlgEquiv.refl

private theorem parameterEquiv_x {a b : B} (h : a = b) : parameterEquiv h (x a) = x b := by cases h; rfl
private theorem parameterEquiv_y {a b : B} (h : a = b) : parameterEquiv h (y a) = y b := by cases h; rfl

private abbrev p := relativeNodalMarkX a m σ
private abbrev q := relativeNodalMarkY a m σ

private def normalizingRingEquiv : Q a ≃ₐ[B] Q (p a m σ * q a m σ) :=
  parameterEquiv (relativeNodalMark_product a m σ hσ).symm

private theorem normalizingRingEquiv_section :
    (originalMark (p a m σ) (q a m σ)).toRingHom.comp (normalizingRingEquiv a m σ hσ).toRingHom =
      sectionEvaluation a m σ := by
  apply NodeTensor.coordinateRingHom_ext a
  · intro b
    rw [sectionEvaluation_coeff a m σ hσ b]
    change originalMark (p a m σ) (q a m σ)
      (normalizingRingEquiv a m σ hσ (algebraMap B (Q a) b)) = b
    rw [AlgEquiv.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · change originalMark (p a m σ) (q a m σ) (normalizingRingEquiv a m σ hσ (x a)) = p a m σ
    rw [normalizingRingEquiv, parameterEquiv_x]
    change Polynomial.aevalAeval (p a m σ) (q a m σ) (innerX B) = p a m σ
    exact Polynomial.aevalAeval_X _ _
  · change originalMark (p a m σ) (q a m σ) (normalizingRingEquiv a m σ hσ (y a)) = q a m σ
    rw [normalizingRingEquiv, parameterEquiv_y]
    change Polynomial.aevalAeval (p a m σ) (q a m σ) (outerY B) = q a m σ
    exact Polynomial.aevalAeval_Y _ _

private def normalizingRingHom :
    CommRingCat.of (Q a) ⟶ CommRingCat.of (OriginalRing (p a m σ) (q a m σ)) :=
  CommRingCat.ofHom (normalizingRingEquiv a m σ hσ).toRingHom

private def inverseNormalizingRingHom :
    CommRingCat.of (OriginalRing (p a m σ) (q a m σ)) ⟶ CommRingCat.of (Q a) :=
  CommRingCat.ofHom (normalizingRingEquiv a m σ hσ).symm.toRingHom

private def modelSectionRingHom :
    CommRingCat.of (OriginalRing (p a m σ) (q a m σ)) ⟶ CommRingCat.of B :=
  CommRingCat.ofHom (originalMark (p a m σ) (q a m σ)).toRingHom

/-- The relative nodal chart with its extracted section is the original marked `u*v` model. -/
def relativeNodalMarkModelIso :
    Spec (CommRingCat.of (OriginalRing (p a m σ) (q a m σ))) ≅ Spec (CommRingCat.of (Q a)) where
  hom := Spec.map (normalizingRingHom a m σ hσ)
  inv := Spec.map (inverseNormalizingRingHom a m σ hσ)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have e : inverseNormalizingRingHom a m σ hσ ≫ normalizingRingHom a m σ hσ = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      exact (normalizingRingEquiv a m σ hσ).apply_symm_apply b
    rw [e, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have e : normalizingRingHom a m σ hσ ≫ inverseNormalizingRingHom a m σ hσ = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      exact (normalizingRingEquiv a m σ hσ).symm_apply_apply b
    rw [e, Spec.map_id]

private theorem relativeNodalMarkModelIso_hom_section :
    Spec.map (modelSectionRingHom a m σ) ≫
      (relativeNodalMarkModelIso a m σ hσ).hom = σ ≫ m := by
  simp only [relativeNodalMarkModelIso, ← Spec.map_comp]
  have he : normalizingRingHom a m σ hσ ≫ modelSectionRingHom a m σ = Spec.preimage (σ ≫ m) := by
    apply CommRingCat.hom_ext
    exact normalizingRingEquiv_section a m σ hσ
  rw [he, Spec.map_preimage]

/-- The original chart map expressed in the marked coordinates of its actual section. -/
def normalizedRelativeNodalChart : C ⟶ Spec (CommRingCat.of (OriginalRing (p a m σ) (q a m σ))) :=
  m ≫ (relativeNodalMarkModelIso a m σ hσ).inv

/-- Normalization preserves the actual lifted section as the original marked model section. -/
theorem normalizedRelativeNodalChart_section :
    σ ≫ normalizedRelativeNodalChart a m σ hσ =
      Spec.map (CommRingCat.ofHom (originalMark (p a m σ) (q a m σ)).toRingHom) := by
  rw [normalizedRelativeNodalChart, ← Category.assoc, ← relativeNodalMarkModelIso_hom_section a m σ hσ,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

private theorem relativeNodalMarkModelIso_hom_over :
    (relativeNodalMarkModelIso a m σ hσ).hom ≫ relativeAffineNodeProjection a =
      relativeAffineNodeProjection (p a m σ * q a m σ) := by
  simp only [relativeNodalMarkModelIso, relativeAffineNodeProjection, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change normalizingRingEquiv a m σ hσ (NodeTensor.coefficientHom a b) =
    NodeTensor.coefficientHom (p a m σ * q a m σ) b
  simp only [NodeTensor.coefficientHom_eq_algebraMap, AlgEquiv.commutes]

/-- Normalization preserves the actual relative projection to the coefficient scheme. -/
theorem normalizedRelativeNodalChart_over :
    normalizedRelativeNodalChart a m σ hσ ≫ relativeAffineNodeProjection (p a m σ * q a m σ) =
      m ≫ relativeAffineNodeProjection a := by
  rw [normalizedRelativeNodalChart, Category.assoc, ← relativeNodalMarkModelIso_hom_over a m σ hσ,
    Iso.inv_hom_id_assoc]

/-- An actual étale chart remains étale under the normalization. -/
theorem normalizedRelativeNodalChart_etale [Etale m] : Etale (normalizedRelativeNodalChart a m σ hσ) := by
  unfold normalizedRelativeNodalChart
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
