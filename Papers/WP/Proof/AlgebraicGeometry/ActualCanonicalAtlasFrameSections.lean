import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineFrameSheafReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! The actual scheme frame of the canonical atlas reads the same
local section coefficient as its original over-site frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (x : X)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F

set_option maxHeartbeats 1400000 in
-- The actual over-frame and the actual restricted scheme frame share the same component.
/-- The canonical atlas frame on the actual affine chart, evaluated
on sections of any of its opens, is the original coefficient frame
on that precise image open. -/
theorem actualCanonicalModuleAtlasLine_frame_app
    (V : (O F x).toScheme.Opens) (s : Γ((M F).restrict (O F x).ι, V)) :
    (actualCanonicalModuleAtlasLine_frame F x).hom.app V s =
      actualCanonicalModuleAtlasLine_sectionFrame F ((O F x).ι_image_le V)
        (((M F).restrictAppIso (O F x).ι V).hom s) := by
  unfold actualCanonicalModuleAtlasLine_frame
  change (unitFrameToScheme X (M F) (O F x)
      (actualZariskiGluedLine_overFrame _ _ _ _ x)).hom.app V s = _
  exact unitFrameToScheme_app X (M F) (O F x) _ V s


set_option maxRecDepth 2400 in
set_option maxHeartbeats 3200000 in
-- Combine the physical chart section frame with the literal coefficient pullback.
/-- On any actual subopen of the original frame, the affine atlas
readout in adjoint form sends a section to its original coefficient
pulled into the actual affine chart frame. -/
theorem actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_app
    {V : X.Opens} (hV : V ≤ O F x) (t : Γ(M F, V)) :
    let := (F x).ground
    let A := (F x).ring
    let L := (F x).line.coefficientModule
    let u := (F x).toOriginal
    let z := (tildeSelf (R := A)).inv ≫ (tilde.functor A).map (F x).frame.toModuleIso.hom
    ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv (M F) (tilde (R := A) L)
        (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app V t =
      z.app (u ⁻¹ᵁ V) (u.app V (actualCanonicalModuleAtlasLine_sectionFrame F hV t)) := by
  let := (F x).ground
  let A := (F x).ring
  let L := (F x).line.coefficientModule
  let u := (F x).toOriginal
  let i := (O F x).ι
  let g := u.isoOpensRange.hom
  let h := Scheme.Hom.isoOpensRange_hom_ι u
  let r := (actualCanonicalModuleAtlasLine_frame F x).hom
  let z := (tildeSelf (R := A)).inv ≫ (tilde.functor A).map (F x).frame.toModuleIso.hom
  let c := actualCanonicalModuleAtlasLine_sectionFrame F hV t
  have hr : r.app (i ⁻¹ᵁ V) ((M F).presheaf.map (homOfLE (i.image_preimage_le V)).op t) =
      i.app V c := by
    rw [show r = (actualCanonicalModuleAtlasLine_frame F x).hom from rfl,
      actualCanonicalModuleAtlasLine_frame_app F x,
      Scheme.Opens.ι_app]
    change actualCanonicalModuleAtlasLine_sectionFrame F ((i.image_preimage_le V).trans hV)
        ((M F).presheaf.map (homOfLE (i.image_preimage_le V)).op t) =
      X.presheaf.map (homOfLE (i.image_preimage_le V)).op c
    exact actualCanonicalModuleAtlasLine_sectionFrame_restrict F hV (i.image_preimage_le V) t
  let d := (Scheme.Modules.pullbackComp g i).inv.app (M F) ≫
    (Scheme.Modules.pullback g).map
      ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app (M F) ≫ r) ≫
    (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso g).hom ≫ z
  have h₀ :
      (Scheme.Modules.pullbackCongr h).inv = (Scheme.Modules.pullbackCongr h.symm).hom := by
    have aux {U W : Scheme.{0}} {a b : U ⟶ W} (e : a = b) :
        (Scheme.Modules.pullbackCongr e).inv = (Scheme.Modules.pullbackCongr e.symm).hom := by
      subst b
      rfl
    exact aux h
  have hd : (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom =
      (Scheme.Modules.pullbackCongr h.symm).hom.app (M F) ≫ d := by
    change (Scheme.Modules.pullbackCongr h).inv.app (M F) ≫ d = _
    rw [h₀]
  change ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv (M F) (tilde (R := A) L)
    (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app V t = z.app _ (u.app V c)
  rw [hd]
  exact actualOpenFrame_pullback_adjoint_app i g h.symm r z V t c hr

end WP.AlgebraicGeometry.MarkedCurves
