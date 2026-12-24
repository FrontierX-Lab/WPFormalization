import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTopSections
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenDifferential

/-! The original affine frame evaluates its original derivative on the
genuine canonical atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal

set_option maxRecDepth 2450 in
set_option maxHeartbeats 2700000 in
-- Calculate in the literal coordinate rings of the original frame and its image.
/-- In the original frame, an actual canonical derivative of an
original affine coordinate reads as its original fundamental vector. -/
theorem actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart_derivative
    (a : (F x).ring) :
    let := (F x).ground
    let L := (F x).line
    let U := O F x
    let v := u F x
    let h := v.preimage_opensRange
    let hU := (F x).originalOpen_isAffine
    let s := (F x).fromAffineOpen hU le_rfl
    let t := actualCanonicalModuleAtlasLine_affineDerivative F hU le_rfl ((Spec.preimage s) a)
    L.sheaf.presheaf.map (eqToHom h.symm).op
        (((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv (M F) L.sheaf
          (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app U t) =
      (tilde.isoTop (R := (F x).ring) L.coefficientModule).hom
        (L.fundamental (D K (F x).ring a)) := by
  let := (F x).ground
  let L := (F x).line
  let A := (F x).ring
  let U := O F x
  let E := Γ(X, U)
  let v := u F x
  let h := v.preimage_opensRange
  let hU := (F x).originalOpen_isAffine
  let s := (F x).fromAffineOpen hU le_rfl
  let α := Spec.preimage s
  let β := affineTargetSectionMap v h
  let t := actualCanonicalModuleAtlasLine_affineDerivative F hU le_rfl (α a)
  have hRing : α ≫ β = 𝟙 A := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    apply (cancel_mono v).1
    rw [Category.assoc, (F x).fromAffineOpen_comp hU le_rfl, Category.id_comp]
    exact specMap_affineTargetSectionMap v h hU
  have hc (b : A) : β (α b) = b := ConcreteCategory.congr_hom hRing b
  let : Algebra K E := actualAffineMapAlgebra (hU.fromSpec ≫ p)
  let : Algebra A E := actualAffineMapAlgebra s
  let : IsScalarTower K A E := (F x).overlapGroundTower hU le_rfl
  let : Algebra.Etale A E := (F x).overlapEtale hU le_rfl
  have hCoeff : actualCanonicalModuleAtlasLine_sectionFrame F (show U ≤ U from le_rfl) t =
      algebraMap A E ((F x).frame.symm (L.fundamental (D K A a))) := by
    dsimp only [t]
    rw [actualCanonicalModuleAtlasLine_affineDerivative_coefficient F hU le_rfl]
    let w := L.fundamental (D K A a)
    have he : L.extensionFundamental (T := E) (D K E (algebraMap A E a)) = (1 : E) ⊗ₜ[A] w := by
      change (AlgebraTensorModule.lTensor E E L.fundamental)
        ((tensorKaehlerEquivOfFormallyEtale K A E).symm (D K E (algebraMap A E a))) = _
      rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
    change (extensionFrame (T := E) (F x).frame).symm
      (L.extensionFundamental (T := E) (D K E (algebraMap A E a))) = _
    rw [he]
    apply (extensionFrame (T := E) (F x).frame).injective
    rw [LinearEquiv.apply_symm_apply, extensionFrame_apply]
    let b := (F x).frame.symm w
    have hb : w = b • (F x).frame 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    rw [hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  change L.sheaf.presheaf.map (eqToHom h.symm).op
      (((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv (M F) L.sheaf
        (actualCanonicalModuleAtlasLine_affineFrameIso F x).hom).app U t) =
    (tilde.isoTop (R := A) L.coefficientModule).hom (L.fundamental (D K A a))
  rw [actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart F x t]
  change (tilde.isoTop (R := A) L.coefficientModule).hom
    ((F x).frame (β (actualCanonicalModuleAtlasLine_sectionFrame F (show U ≤ U from le_rfl) t))) = _
  rw [hCoeff]
  change (tilde.isoTop (R := A) L.coefficientModule).hom
    ((F x).frame (β (α ((F x).frame.symm (L.fundamental (D K A a)))))) = _
  rw [hc, LinearEquiv.apply_symm_apply]

end WP.AlgebraicGeometry.MarkedCurves
