import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! The affine top coefficient of the unit-to-tilde frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem unitTilde_top {A : CommRingCat.{0}} (a : A) :
    (tildeSelf (R := A)).inv.app ⊤ ((Scheme.ΓSpecIso A).inv a) =
      (tilde.isoTop (R := A) (ModuleCat.of A A)).hom a := by
  rfl

set_option maxHeartbeats 1700000 in
-- Use exact maps at the top section of Spec A before computing the frame.
/-- The scalar frame into an affine associated module sends a top
coefficient to the corresponding original frame vector. -/
theorem affineTildeFrame_top {A : CommRingCat.{0}} {P : ModuleCat.{0} A}
    (f : ModuleCat.of A A ⟶ P) (a : Γ(Spec A, ⊤)) :
    Scheme.Modules.Hom.app ((tildeSelf (R := A)).inv ≫ (tilde.functor A).map f) ⊤ a =
      (tilde.isoTop (R := A) P).hom (f ((Scheme.ΓSpecIso A).hom a)) := by
  have h : (Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom a) = a :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).hom_inv_id a
  conv_lhs => rw [← h, WP.Geometry.ModuleHomSheaf.Pullback.schemeHom_comp_apply, unitTilde_top]
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) ((Scheme.ΓSpecIso A).hom a)

/-- If the chosen affine source open is the full spectrum, the canonical
section transport computes the same frame vector as the top coefficient. -/
theorem affineTildeFrame_transport_top {A : CommRingCat.{0}} {P : ModuleCat.{0} A}
    (f : ModuleCat.of A A ⟶ P) {V : (Spec A).Opens} (e : V = ⊤) (a : Γ(Spec A, V)) :
    (tilde (R := A) P).presheaf.map (eqToHom e.symm).op
      (Scheme.Modules.Hom.app ((tildeSelf (R := A)).inv ≫ (tilde.functor A).map f) V a) =
      (tilde.isoTop (R := A) P).hom
        (f ((Scheme.ΓSpecIso A).hom ((Spec A).presheaf.map (eqToHom e.symm).op a))) := by
  subst V
  simp only [eqToHom_refl, op_id]
  rw [(tilde (R := A) P).presheaf.map_id, (Spec A).presheaf.map_id]
  exact affineTildeFrame_top f a

end WP.AlgebraicGeometry.MarkedCurves
