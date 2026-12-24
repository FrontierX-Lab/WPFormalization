import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorSections
import Papers.WP.Proof.AlgebraicGeometry.AffineLineCoactionEffectiveDescent

/-! The two actual affine presentations of the original canonical
frame use the same tensor identification of scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [Field R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra (F x).ring T]

set_option maxRecDepth 1900 in
set_option maxHeartbeats 1400000 in
-- The associated affine scalar extension and tensor readout share the same original affine framing.
/-- The original scalar-frame readout followed by the genuine tensor
identification is the actual affine tensor readout. -/
theorem actualCanonicalModuleAtlasLine_affineFrameScalarIso_tensor
    (a : (F x).ring →+* T) (ha : a = algebraMap (F x).ring T) :
    let := (F x).ground
    let L : ModuleCat.{0} (F x).ring := (F x).line.coefficientModule
    let c : (F x).ring ⟶ CommRingCat.of T := CommRingCat.ofHom a
    let P := (Scheme.Modules.pullback (Spec.map c ≫ (F x).toOriginal)).obj
      (actualCanonicalModuleAtlasLine F)
    let Q := tilde (R := CommRingCat.of T) (ModuleCat.of T (T ⊗[(F x).ring] L))
    let s : P ≅ Q := actualCanonicalModuleAtlasLine_affineFrameScalarIso F x (B := T) a ≪≫
      (tilde.functor (CommRingCat.of T)).mapIso (affineCoefficientTensorIso a ha L)
    let t : P ≅ Q := actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) c ha
    s = t := by
  let := (F x).ground
  let L : ModuleCat.{0} (F x).ring := (F x).line.coefficientModule
  let c : (F x).ring ⟶ CommRingCat.of T := CommRingCat.ofHom a
  let P := Scheme.Modules.pullback (Spec.map c)
  let M := actualCanonicalModuleAtlasLine F
  let E := ((Scheme.Modules.pullbackComp (Spec.map c) (F x).toOriginal).app M).symm
  let D := P.mapIso (actualCanonicalModuleAtlasLine_affineFrameIso F x)
  let B := (affineAssociatedModuleBaseChangeIso c).app L
  let τ := (tilde.functor (CommRingCat.of T)).mapIso (affineCoefficientTensorIso a ha L)
  change (E ≪≫ D ≪≫ B) ≪≫ τ = E ≪≫ D ≪≫ (B ≪≫ τ)
  simp only [Iso.trans_assoc]

/-- For the literal algebra map, the two coefficient identifications
are the same transport of the same affine module. -/
theorem affineCoefficientTensorIso_algebraMap {A T : Type} [CommRing A] [CommRing T] [Algebra A T]
    (L : ModuleCat.{0} A) :
    affineCoefficientTensorIso (algebraMap A T) rfl L =
      eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj (S := T) L) := by
  rfl

end WP.AlgebraicGeometry.MarkedCurves
