import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasChoice
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange
import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal

/-! Read the actual canonical atlas on the literal affine scheme
carrying each of its original coefficient modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of R)} (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (x : X)

private abbrev A := (F x).ring
private abbrev U := (F x).originalOpen
private abbrev u := (F x).toOriginal
private abbrev g := (u F x).isoOpensRange.hom
private abbrev M := actualCanonicalModuleAtlasLine F

set_option maxHeartbeats 1400000 in
-- Read the glued original local frame before using the actual affine tilde of its coefficient module.
/-- The actual canonical line pulls back along its original affine
frame morphism to the associated sheaf of its exact original
coefficient module. -/
def actualCanonicalModuleAtlasLine_affineFrameIso :
    let _ := (F x).ground
    (Scheme.Modules.pullback (u F x)).obj (M F) ≅ (F x).line.sheaf := by
  let _ := (F x).ground
  let B := A F x
  let e₀ := (Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_hom_ι (u F x))).symm.app (M F)
  let e₁ := ((Scheme.Modules.pullbackComp (g F x) (U F x).ι).app (M F)).symm
  let e₂ := (Scheme.Modules.restrictFunctorIsoPullback (U F x).ι).symm.app (M F) ≪≫
    actualCanonicalModuleAtlasLine_frame F x
  let e₃ := WP.Geometry.GlobalConormal.unitPullbackIso (g F x)
  exact e₀ ≪≫ e₁ ≪≫ (Scheme.Modules.pullback (g F x)).mapIso e₂ ≪≫ e₃ ≪≫
    (AlgebraicGeometry.tildeSelf (R := B)).symm ≪≫
    (AlgebraicGeometry.tilde.functor B).mapIso (F x).frame.toModuleIso

variable {B : Type} [CommRing B] (a : A F x →+* B)

set_option maxHeartbeats 1300000 in
-- Use the actual scalar-extension isomorphism for associated modules on the genuine affine chart.
/-- Pulling the original local canonical atlas to an affine scheme over
the chart computes the associated sheaf of the literal extended
original canonical coefficient module. -/
def actualCanonicalModuleAtlasLine_affineFrameScalarIso :
    let _ := (F x).ground
    let c := CommRingCat.ofHom a
    (Scheme.Modules.pullback (Spec.map c ≫ u F x)).obj (M F) ≅
      AlgebraicGeometry.tilde ((ModuleCat.extendScalars a).obj (F x).line.coefficientModule) := by
  let _ := (F x).ground
  let c := CommRingCat.ofHom a
  let v := Spec.map c
  let E := actualCanonicalModuleAtlasLine_affineFrameIso F x
  exact ((Scheme.Modules.pullbackComp v (u F x)).app (M F)).symm ≪≫
    (Scheme.Modules.pullback v).mapIso E ≪≫
    (affineAssociatedModuleBaseChangeIso c).app (F x).line.coefficientModule

variable {C D : Type} [CommRing C] [CommRing D] (b : B →+* C) (c : C →+* D)

set_option maxHeartbeats 1450000 in
-- Keep all three actual affine coefficient maps through scalar extension associativity.
/-- The actual affine frame readout keeps the exact iterated extension
of the original canonical coefficients through the three supplied maps. -/
def actualCanonicalModuleAtlasLine_affineFrameTripleScalarIso :
    let _ := (F x).ground
    let k := CommRingCat.ofHom (c.comp (b.comp a))
    (Scheme.Modules.pullback (Spec.map k ≫ u F x)).obj (M F) ≅
      AlgebraicGeometry.tilde ((ModuleCat.extendScalars c).obj
        ((ModuleCat.extendScalars b).obj
          ((ModuleCat.extendScalars a).obj (F x).line.coefficientModule))) := by
  let _ := (F x).ground
  let P := (F x).line.coefficientModule
  let E := (ModuleCat.extendScalarsComp (b.comp a) c).app P ≪≫
    (ModuleCat.extendScalars c).mapIso ((ModuleCat.extendScalarsComp a b).app P)
  exact actualCanonicalModuleAtlasLine_affineFrameScalarIso F x (c.comp (b.comp a)) ≪≫
    (AlgebraicGeometry.tilde.functor (CommRingCat.of D)).mapIso E

end WP.AlgebraicGeometry.MarkedCurves
