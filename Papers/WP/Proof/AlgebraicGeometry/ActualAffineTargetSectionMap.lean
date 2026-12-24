import Mathlib.AlgebraicGeometry.AffineScheme

/-! The ring map induced on an affine source by a genuine target open. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

variable {A : CommRingCat.{0}} {X : Scheme.{0}} (u : Spec A ⟶ X)
  {U : X.Opens} (e : u ⁻¹ᵁ U = ⊤)

/-- The actual pullback of a coefficient on an open containing the
image of an affine scheme, read in the affine coordinate ring. -/
def affineTargetSectionMap : Γ(X, U) ⟶ A :=
  u.appLE U ⊤ e.symm.le ≫ (Scheme.ΓSpecIso A).hom

/-- Restricting functions to the actual affine source gives its
factorization through the affine target open. -/
theorem specMap_affineTargetSectionMap (hU : IsAffineOpen U) :
    Spec.map (affineTargetSectionMap u e) ≫ hU.fromSpec = u := by
  rw [affineTargetSectionMap, Spec.map_comp, Category.assoc,
    hU.SpecMap_appLE_fromSpec u (isAffineOpen_top (Spec A)) e.symm.le,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- The actual section map is the ring map of any supplied
factorization through the same genuine affine target open. -/
theorem affineTargetSectionMap_eq_preimage (hU : IsAffineOpen U)
    (v : Spec A ⟶ Spec Γ(X, U)) (hv : v ≫ hU.fromSpec = u) :
    affineTargetSectionMap u e = Spec.preimage v := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  exact (cancel_mono hU.fromSpec).1 ((specMap_affineTargetSectionMap u e hU).trans hv.symm)

/-- The ring map can equivalently be computed by the canonical
transport from the full preimage open to the top open. -/
theorem affineTargetSectionMap_eq_app_transport :
    affineTargetSectionMap u e = u.app U ≫
      (Spec A).presheaf.map (eqToHom e.symm).op ≫ (Scheme.ΓSpecIso A).hom := by
  rfl

end AlgebraicGeometry
