import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnitSectionTransport

/-! Restriction along the identity and the actual identity comparison on modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Sections

variable {S T : Scheme.{0}} {M : S.Modules} {N : T.Modules}
    (t : T ⟶ S) (a : (Scheme.Modules.pullback t).obj M ⟶ N)
    (x : unit S ≅ M) (y : unit T ≅ N)

private theorem homEquiv_comp_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {M : C} {N : D} (t : L₁.obj M ⟶ N) :
    b.homEquiv M N (α.app M ≫ t) =
      a.homEquiv M N t ≫ (conjugateEquiv a b α).app N := by
  simp only [CategoryTheory.Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv, Category.assoc,
    ← (conjugateEquiv a b α).naturality t, Category.assoc]


theorem send_identity {P : S.Modules} (b : (Scheme.Modules.pullback (𝟙 S)).obj M ⟶ P)
    (z : Γ(M,⊤)) :
    send (𝟙 S) b (U := ⊤) (V := ⊤) le_rfl z =
      ((Scheme.Modules.pullbackId S).inv.app M ≫ b).app ⊤ z := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 S)
  let p := (Scheme.Modules.pullbackId S).app M
  let w := p.inv ≫ b
  have h := homEquiv_comp_conjugate (CategoryTheory.Adjunction.id (C := S.Modules)) E
    (Scheme.Modules.pullbackId S).hom w
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  change E.homEquiv M P (p.hom ≫ p.inv ≫ b) =
    w ≫ (Scheme.Modules.pushforwardId S).inv.app P at h
  rw [Iso.hom_inv_id_assoc] at h
  rw [send_top, h, schemeHom_comp_apply, Scheme.Modules.pushforwardId_inv_app_app]
  rfl

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
