import Papers.WP.Proof.AlgebraicGeometry.AffineQuasicoherentSectionScalarChange
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! The original section maps used on all affine overlaps of a separated scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}

/-- The actual coefficient restriction for an inclusion of scheme opens. -/
abbrev openCoefficientRestriction (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- The literal restriction of sections of the original module sheaf over its coefficient map. -/
def openModuleRestriction (h : V ≤ U) :
    Γ(M, U) →ₛₗ[openCoefficientRestriction h] Γ(M, V) where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' := M.map_smul (homOfLE h)

theorem openModuleRestriction_apply (h : V ≤ U) (x : Γ(M, U)) :
    openModuleRestriction M h x = M.presheaf.map (homOfLE h).op x := rfl

@[simp]
theorem openCoefficientRestriction_refl :
    openCoefficientRestriction (X := X) (U := U) le_rfl = RingHom.id _ := by
  change (X.presheaf.map (homOfLE (le_rfl : U ≤ U)).op).hom = _
  rw [show homOfLE (le_rfl : U ≤ U) = 𝟙 U from Subsingleton.elim _ _, op_id, X.presheaf.map_id (op U)]
  rfl

theorem openCoefficientRestriction_trans (h : V ≤ U) (k : W ≤ V) :
    openCoefficientRestriction (k.trans h) = (openCoefficientRestriction k).comp (openCoefficientRestriction h) := by
  change (X.presheaf.map (homOfLE (k.trans h)).op).hom = _
  rw [← homOfLE_comp k h, op_comp, Functor.map_comp]
  rfl

@[simp]
theorem openModuleRestriction_refl (x : Γ(M, U)) :
    openModuleRestriction M le_rfl x = x := by
  rw [openModuleRestriction_apply, show homOfLE (le_rfl : U ≤ U) = 𝟙 U from
    Subsingleton.elim _ _, op_id, M.presheaf.map_id (op U)]
  rfl

theorem openModuleRestriction_trans (h : V ≤ U) (k : W ≤ V) (x : Γ(M, U)) :
    openModuleRestriction M (k.trans h) x = openModuleRestriction M k (openModuleRestriction M h x) := by
  simp only [openModuleRestriction_apply]
  rw [← homOfLE_comp k h, op_comp, Functor.map_comp]
  rfl

/-- The actual map of spectra on two affine opens is the open immersion coming from their inclusion. -/
theorem affineOpenCoefficientRestriction_isOpenImmersion (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  have : IsOpenImmersion (Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU.fromSpec) := by
    rw [hU.map_fromSpec hV]
    infer_instance
  exact IsOpenImmersion.of_comp _ hU.fromSpec

end WP.AlgebraicGeometry.MarkedCurves
