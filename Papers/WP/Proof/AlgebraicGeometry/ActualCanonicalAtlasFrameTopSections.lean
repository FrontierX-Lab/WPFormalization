import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTildeTopFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap

/-! Read the genuine original frame on the whole original affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (x : X)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal

set_option maxRecDepth 2100 in
set_option maxHeartbeats 2400000 in
-- First identify the exact map on the original open, then evaluate its top coefficient.
/-- The original affine atlas frame adjunct, evaluated on a section of
the whole original frame open, is the original frame vector of its
coefficient pulled back to the affine coordinate ring. -/
theorem actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart
    (t : Γ(M F, O F x)) :
    let := (F x).ground
    let L := (F x).line.coefficientModule
    let h : (u F x) ⁻¹ᵁ O F x = ⊤ := (u F x).preimage_opensRange
    let a := actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) t
    let c := affineTargetSectionMap (u F x) h a
    (F x).line.sheaf.presheaf.map (eqToHom h.symm).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (u F x)).homEquiv (M F) (F x).line.sheaf
          (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app (O F x) t) =
      (tilde.isoTop (R := (F x).ring) L).hom ((F x).frame c) := by
  let := (F x).ground
  let A := (F x).ring
  let L := (F x).line.coefficientModule
  let v := u F x
  let h : v ⁻¹ᵁ O F x = ⊤ := v.preimage_opensRange
  let a := actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) t
  let c := affineTargetSectionMap v h a
  let f₀ := (F x).frame.toModuleIso.hom
  let z : SheafOfModules.unit (Spec A).ringCatSheaf ⟶ (F x).line.sheaf :=
    (tildeSelf (R := A)).inv ≫ (tilde.functor A).map f₀
  have hz : ((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv (M F) (F x).line.sheaf
    (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app (O F x) t =
      (Scheme.Modules.Hom.app z (v ⁻¹ᵁ O F x)) (v.app (O F x) a) :=
    actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_app F x le_rfl t
  change (F x).line.sheaf.presheaf.map (eqToHom h.symm).op
    (((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv (M F) (F x).line.sheaf
      (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app (O F x) t) =
    (tilde.isoTop (R := A) L).hom (f₀ c)
  rw [hz]
  exact affineTildeFrame_transport_top f₀ h (v.app (O F x) a)

end WP.AlgebraicGeometry.MarkedCurves
