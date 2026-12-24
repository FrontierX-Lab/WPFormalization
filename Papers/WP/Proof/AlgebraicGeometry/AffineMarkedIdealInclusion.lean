import Papers.WP.Proof.AlgebraicGeometry.AffineSchemeModuleKernel

/-! The associated marked ideal carries the original sheaf inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)

/-- Under the associated-module identification, the original kernel inclusion
is the sheaf of the elementary affine ideal inclusion. -/
theorem affineSectionIdealAssociatedIso_hom_inclusion :
    (affineSectionIdealAssociatedIso ε).hom ≫
        inclusion (Spec.map (CommRingCat.ofHom ε.toRingHom)) =
      (tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (RingHom.ker ε.toRingHom).subtype) ≫ tildeSelf.hom := by
  let A₀ := CommRingCat.of A
  let σ := Spec.map (CommRingCat.ofHom ε.toRingHom)
  let I := RingHom.ker ε.toRingHom
  let i := ModuleCat.ofHom I.subtype
  let Γ₀ := moduleSpecΓFunctor (R := A₀)
  let e := (affineSectionIdealGlobalSections ε).toModuleIso
  let e𝒪 : ModuleCat.of A A ≅ Γ₀.obj (unit (Spec A₀)) :=
    (tilde.toTildeΓNatIso (R := A₀)).app (ModuleCat.of A A) ≪≫
    Γ₀.mapIso (tildeSelf (R := A₀))
  have h : e.hom ≫ i = Γ₀.map (inclusion σ) ≫ e𝒪.inv := rfl
  have hΓ : e.inv ≫ Γ₀.map (inclusion σ) = i ≫ e𝒪.hom := by
    apply (cancel_mono e𝒪.inv).mp
    rw [Category.assoc, ← h, e.inv_hom_id_assoc, Category.assoc, e𝒪.hom_inv_id]
    exact (Category.comp_id i).symm
  let adj := tilde.adjunction (R := A₀)
  have hsource : adj.homEquiv _ _ (affineSectionIdealAssociatedIso ε).hom = e.inv := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
    rfl
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, hsource, Adjunction.homEquiv_naturality_left]
  change e.inv ≫ Γ₀.map (inclusion σ) = i ≫ adj.homEquiv _ _ (tildeSelf (R := A₀)).hom
  rw [Adjunction.homEquiv_unit]
  exact hΓ

/-- The marked ideal inclusion sends a global generator of its associated
module to the same section of the original affine structure sheaf. -/
theorem affineSectionIdealAssociatedIso_generator_inclusion
    (a : RingHom.ker ε.toRingHom) :
    let σ := Spec.map (CommRingCat.ofHom ε.toRingHom)
    let I := ModuleCat.of A (RingHom.ker ε.toRingHom)
    (inclusion σ).app ⊤ ((affineSectionIdealAssociatedIso ε).hom.app ⊤
      ((tilde.adjunction (R := CommRingCat.of A)).unit.app I a)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a.val := by
  let A₀ := CommRingCat.of A
  let σ := Spec.map (CommRingCat.ofHom ε.toRingHom)
  let I := ModuleCat.of A (RingHom.ker ε.toRingHom)
  let R₀ := ModuleCat.of A A
  let i : I ⟶ R₀ := ModuleCat.ofHom (RingHom.ker ε.toRingHom).subtype
  let u := (tilde.adjunction (R := A₀)).unit
  have h := congrArg (fun m : tilde I ⟶ unit (Spec A₀) => m.app ⊤ (u.app I a))
    (affineSectionIdealAssociatedIso_hom_inclusion ε)
  change (inclusion σ).app ⊤ ((affineSectionIdealAssociatedIso ε).hom.app ⊤ (u.app I a))
      = (Scheme.ΓSpecIso A₀).inv a.val
  rw [show (inclusion σ).app ⊤ ((affineSectionIdealAssociatedIso ε).hom.app ⊤ (u.app I a)) =
    (tildeSelf (R := A₀)).hom.app ⊤
      (((tilde.functor A₀).map i).app ⊤ (u.app I a)) from h]
  have hi := ConcreteCategory.congr_hom (u.naturality i) a
  change u.app R₀ (i a) = (((tilde.functor A₀).map i).app ⊤ (u.app I a)) at hi
  rw [← hi]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
