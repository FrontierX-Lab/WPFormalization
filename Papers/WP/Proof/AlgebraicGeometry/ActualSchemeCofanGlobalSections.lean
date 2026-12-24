import Papers.WP.Proof.AlgebraicGeometry.ActualRationalCoproductGlobalSections

/-! The actual global functions on the coproduct of original schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {ι : Type} {V : ι → Scheme.{0}} {Y : Scheme.{0}} (a : ∀ i, V i ⟶ Y)
  (h : IsColimit (Cofan.mk Y a))

private def cofanSections : Γ(Y, ⊤) →+* (∀ i, Γ(V i, ⊤)) := RingHom.pi fun i => (a i).appTop.hom

include h in
private theorem cofanSections_bijective : Function.Bijective (cofanSections a) := by
  constructor
  · intro s t eq
    let E : (∐ V) ≅ Y := (colimit.isColimit (Discrete.functor V)).coconePointUniqueUpToIso h
    have hLeft (u : Γ(Y, ⊤)) : E.inv.appTop (E.hom.appTop u) = u := by
      rewrite [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
        Scheme.Hom.id_appTop]
      rfl
    apply (show Function.LeftInverse E.inv.appTop E.hom.appTop from hLeft).injective
    apply (sigmaOpenCover V).ext_elem
    intro i
    have hE : Sigma.ι V i ≫ E.hom = a i :=
      (colimit.isColimit (Discrete.functor V)).comp_coconePointUniqueUpToIso_hom h ⟨i⟩
    have hi : (a i).appTop s = (a i).appTop t := congr_fun eq i
    rw [← hE, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply] at hi
    exact hi
  · intro s
    let R := ∀ i, Γ(V i, ⊤)
    let π (i : ι) := CommRingCat.ofHom (Pi.evalRingHom (fun i => Γ(V i, ⊤)) i)
    let φ : Y ⟶ Spec (CommRingCat.of R) :=
      h.desc (Cofan.mk _ (fun i => (V i).toSpecΓ ≫ Spec.map (π i)))
    refine ⟨GroundSections.constants φ s, ?_⟩
    funext i
    have hφ : a i ≫ φ = (V i).toSpecΓ ≫ Spec.map (π i) := h.fac _ ⟨i⟩
    change (GroundSections.constants φ ≫ (a i).appTop) s = s i
    rewrite [GroundSections.constants_naturality, hφ, GroundSections.constants,
      Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- Restriction along the given actual coprojections identifies the genuine
global ring of the coproduct with the product of the original global rings. -/
def actualSchemeCofanGlobalSectionsEquiv : Γ(Y, ⊤) ≃+* (∀ i, Γ(V i, ⊤)) :=
  RingEquiv.ofBijective (cofanSections a) (cofanSections_bijective a h)

@[simp] theorem actualSchemeCofanGlobalSectionsEquiv_apply (s : Γ(Y, ⊤)) (i : ι) :
    actualSchemeCofanGlobalSectionsEquiv a h s i = (a i).appTop s := rfl

end WP.AlgebraicGeometry.MarkedCurves
