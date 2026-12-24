import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTopSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePullbackAdjointTop
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackAdjointFrame

/-! Top sections of the original affine atlas in a genuine tensor extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra (F x).ring T]
  (a : (F x).ring ⟶ CommRingCat.of T) (ha : a.hom = algebraMap (F x).ring T)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal
private abbrev v := Spec.map a ≫ u F x
private abbrev A := (F x).ring

set_option maxRecDepth 1700 in
set_option maxHeartbeats 1900000 in
-- Retain the literal affineReadout and scalar tensor isomorphism used in the normalized comparison.
/-- The actual tensor readout of an original canonical atlas on the
affine extension uses the original affine frame followed by the
genuine affine tensor pullback. -/
def actualCanonicalModuleAtlasLine_affineFrameTensorIso :
    let := (F x).ground
    (Scheme.Modules.pullback (v F x a)).obj (M F) ≅
      tilde (R := CommRingCat.of T)
        (ModuleCat.of T (T ⊗[(F x).ring] (F x).line.coefficientModule)) := by
  let := (F x).ground
  let L := (F x).line.coefficientModule
  exact ((Scheme.Modules.pullbackComp (Spec.map a) (u F x)).app (M F)).symm ≪≫
    (Scheme.Modules.pullback (Spec.map a)).mapIso
      (actualCanonicalModuleAtlasLine_affineFrameIso F x) ≪≫ affineTensorPullback a ha L

set_option maxRecDepth 2200 in
set_option maxHeartbeats 2200000 in
-- First compute the original affine frame vector, then its actual scalar extension.
/-- On the original frame open, the tensor-frame adjunct reads the
original coefficient as its literal vector extended by one. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_fullChart
    (t : Γ(M F, O F x)) :
    let := (F x).ground
    let L := (F x).line.coefficientModule
    let P := ModuleCat.of T (T ⊗[A F x] L)
    let N := tilde (R := CommRingCat.of T) P
    let e := (u F x).preimage_opensRange
    let h : (v F x a) ⁻¹ᵁ O F x = ⊤ := congrArg (fun W ↦ (Spec.map a) ⁻¹ᵁ W) e
    let c := affineTargetSectionMap (u F x) e
      (actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) t)
    N.presheaf.map (eqToHom h.symm).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (v F x a)).homEquiv (M F) N
        (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom).app (O F x) t) =
      (tilde.isoTop (R := CommRingCat.of T) P).hom ((1 : T) ⊗ₜ[A F x] (F x).frame c) := by
  let := (F x).ground
  let L := (F x).line.coefficientModule
  let P := ModuleCat.of T (T ⊗[A F x] L)
  let N := tilde (R := CommRingCat.of T) P
  let e := (u F x).preimage_opensRange
  let h : (v F x a) ⁻¹ᵁ O F x = ⊤ := congrArg (fun W ↦ (Spec.map a) ⁻¹ᵁ W) e
  let c := affineTargetSectionMap (u F x) e
    (actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) t)
  let j := (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom
  let k := (affineTensorPullback a ha L).hom
  change N.presheaf.map (eqToHom h.symm).op
    (((Scheme.Modules.pullbackPushforwardAdjunction (v F x a)).homEquiv (M F) N
      ((Scheme.Modules.pullbackComp (Spec.map a) (u F x)).inv.app (M F) ≫
        (Scheme.Modules.pullback (Spec.map a)).map j ≫ k)).app (O F x) t) =
    (tilde.isoTop (R := CommRingCat.of T) P).hom ((1 : T) ⊗ₜ[A F x] (F x).frame c)
  rw [actualAffinePullbackAdjoint_comp_top a (u F x) j k (O F x) e t,
    actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart F x t]
  exact affineTensorPullback_adjoint_top a ha L ((F x).frame c)

end WP.AlgebraicGeometry.MarkedCurves
