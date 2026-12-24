import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineQuotient
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkRestriction

/-! The canonical new marking on the actual affine Proj and its overlap transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsClosedImmersion j]

private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev I (U : X.affineOpens) := j.ker.ideal U
private abbrev U' (U : X.affineOpens) := j ⁻¹ᵁ U.val
private abbrev Q (U : X.affineOpens) := IdealDualCoefficientCokernel (I j U)

variable {U V : X.affineOpens} (h : V ≤ U)

private def markQuotientRestriction : A U ⧸ I j U →+* A V ⧸ I j V :=
  Ideal.quotientMap (I j V) (openCoefficientRestriction h) (j.ker.ideal_le_comap_ideal h)

private theorem markQuotient_evaluation_naturality :
    CommRingCat.ofHom (markQuotientRestriction j h) ≫ (actualClosedMarkAffineQuotient j V).toCommRingCatIso.hom =
      (actualClosedMarkAffineQuotient j U).toCommRingCatIso.hom ≫
        Y.presheaf.map (homOfLE (j.preimage_mono h)).op := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change actualClosedMarkAffineQuotient j V (Ideal.Quotient.mk (I j V) (openCoefficientRestriction h r)) =
    Y.presheaf.map (homOfLE (j.preimage_mono h)).op
      (actualClosedMarkAffineQuotient j U (Ideal.Quotient.mk (I j U) r))
  rw [actualClosedMarkAffineQuotient_mk, actualClosedMarkAffineQuotient_mk]
  exact ConcreteCategory.congr_hom (j.naturality (homOfLE (show V.val ≤ U.val from h)).op) r

private theorem markQuotientIso_naturality :
    (actualClosedMarkAffineQuotientIso j V).hom ≫ Spec.map (CommRingCat.ofHom (markQuotientRestriction j h)) =
      Y.homOfLE (j.preimage_mono h) ≫ (actualClosedMarkAffineQuotientIso j U).hom := by
  let e := (actualClosedMarkAffineQuotient j U).toCommRingCatIso
  let e' := (actualClosedMarkAffineQuotient j V).toCommRingCatIso
  let f := Y.presheaf.map (homOfLE (j.preimage_mono h)).op
  change ((U' j V).toSpecΓ ≫ Spec.map e'.hom) ≫ Spec.map (CommRingCat.ofHom (markQuotientRestriction j h)) =
    Y.homOfLE (j.preimage_mono h) ≫ (U' j U).toSpecΓ ≫ Spec.map e.hom
  rw [Category.assoc, ← Spec.map_comp, markQuotient_evaluation_naturality, Spec.map_comp,
    ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map, Category.assoc]

variable [IsLocallyNoetherian X]

private abbrev dualRestrict :
    Module.Dual (A U) (I j U) →ₛₗ[openCoefficientRestriction h] Module.Dual (A V) (I j V) :=
  let : Fact (V ≤ U) := ⟨h⟩
  affineIdealSheafDualRestriction j.ker

omit [IsClosedImmersion j] in
private theorem dualRestrict_coefficients (r : A U) :
    dualRestrict j h (idealDualCoefficientInclusion (I j U) r) =
      idealDualCoefficientInclusion (I j V) (openCoefficientRestriction h r) := by
  let : Fact (V ≤ U) := ⟨h⟩
  apply affineIdealSheafDual_eq_on_original (U := U) (V := V) j.ker
  intro z
  rw [affineIdealSheafDualRestriction_pairing]
  change openCoefficientRestriction h (r * z.val) =
    openCoefficientRestriction h r * openCoefficientRestriction h z.val
  exact map_mul _ _ _

/-- The local quotient marking evaluates on the literal inverse image of the original mark. -/
def actualClosedMarkToAffineProj (U : X.affineOpens) (e : Q j U ≃ₗ[A U ⧸ I j U] A U ⧸ I j U) :
    (U' j U).toScheme ⟶ actualAffineIdealDualProj j.ker U :=
  (actualClosedMarkAffineQuotientIso j U).hom ≫ idealDualCanonicalMark (I j U) e

/-- The actual local marking is compatible with the original affine-open Proj transition. -/
theorem actualClosedMarkToAffineProj_naturality
    (e : Q j U ≃ₗ[A U ⧸ I j U] A U ⧸ I j U)
    (e' : Q j V ≃ₗ[A V ⧸ I j V] A V ⧸ I j V) :
    actualClosedMarkToAffineProj j V e' ≫ actualAffineIdealDualProj_restriction j.ker h =
      Y.homOfLE (j.preimage_mono h) ≫ actualClosedMarkToAffineProj j U e := by
  have hc := idealDualCanonicalMark_naturality (I j U) (I j V) (openCoefficientRestriction h)
    (j.ker.ideal_le_comap_ideal h) (dualRestrict j h) (dualRestrict_coefficients j h)
    (affineIdealDualRestriction_span j.ker h) e e'
  rw [actualClosedMarkToAffineProj, Category.assoc, actualAffineIdealDualProj_restriction, hc,
    ← Category.assoc, ← markQuotientRestriction, markQuotientIso_naturality, Category.assoc]
  rfl

omit [IsLocallyNoetherian X] in
/-- Locally, the new mark contracts to the original marking on the same scheme. -/
theorem actualClosedMarkToAffineProj_contracts (U : X.affineOpens)
    (e : Q j U ≃ₗ[A U ⧸ I j U] A U ⧸ I j U) :
    actualClosedMarkToAffineProj j U e ≫ actualAffineIdealDualProj_toBase j.ker U ≫ U.property.fromSpec =
      (U' j U).ι ≫ j := by
  rw [actualClosedMarkToAffineProj, Category.assoc, ← Category.assoc (idealDualCanonicalMark _ _),
    idealDualCanonicalMark_over]
  exact actualClosedMarkAffineQuotientIso_original j U

end WP.AlgebraicGeometry.MarkedCurves
