import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Whiskering

/-! The original slice presheaf as a presheaf over the original representable base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite

universe u v

namespace WP.AlgebraicGeometry

variable {C : Type v} [Category.{u} C] (S : C)

/-- A scheme test over its fixed base is the corresponding arrow from its Yoneda presheaf. -/
def actualSliceYonedaCostructuredEquiv : Over S ≌ CostructuredArrow yoneda (yoneda.obj S) :=
  (CostructuredArrow.post (𝟭 C) yoneda S).asEquivalence.trans
    (CostructuredArrow.mapNatIso (Functor.leftUnitor yoneda))

private theorem costructured_hom (X : Over S) :
    ((actualSliceYonedaCostructuredEquiv S).functor.obj X).hom = yoneda.map X.hom :=
  Category.id_comp (yoneda.map X.hom)

/-- A presheaf on the original slice is a presheaf over the original representable base. -/
def actualSliceOverYonedaEquiv : Over (yoneda.obj S) ≌ ((Over S)ᵒᵖ ⥤ Type u) :=
  (overEquivPresheafCostructuredArrow (yoneda.obj S)).trans
    (actualSliceYonedaCostructuredEquiv S).op.symm.congrLeft

/-- Retain the original base projection when replacing a represented total presheaf by its
actual representing object. -/
def actualOverYonedaRepresentingIso {D : Over (yoneda.obj S)} {X : C}
    (e : yoneda.obj X ≅ D.left) :
    Σ p : X ⟶ S, (Over.post (X := S) yoneda).obj (Over.mk p) ≅ D := by
  let f := e.hom ≫ D.hom
  let p := yoneda.preimage f
  refine ⟨p, Over.isoMk e ?_⟩
  exact (yoneda.map_preimage f).symm

/-- Sending the original relative Yoneda point scheme through the presheaf equivalence
recovers its ordinary Yoneda presheaf on the original slice. -/
def actualSliceOverYonedaRepresentableIso (X : Over S) :
    (actualSliceOverYonedaEquiv S).functor.obj ((Over.post yoneda).obj X) ≅ yoneda.obj X := by
  let e := actualSliceYonedaCostructuredEquiv S
  let Q := overEquivPresheafCostructuredArrow (yoneda.obj S)
  let E := CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow (yoneda.obj S)
  let Z := e.functor.obj X
  let hZ : (Over.post yoneda).obj X ≅
      (CostructuredArrow.toOver yoneda (yoneda.obj S)).obj Z :=
    Over.isoMk (Iso.refl _) ((Category.id_comp Z.hom).trans (costructured_hom S X))
  let a : Q.functor.obj ((Over.post yoneda).obj X) ≅ yoneda.obj Z :=
    Q.functor.mapIso hZ ≪≫ E.app Z
  let b : e.functor.op ⋙ yoneda.obj Z ≅ yoneda.obj X :=
    NatIso.ofComponents
      (fun V => (e.fullyFaithfulFunctor.homEquiv (X := V.unop) (Y := X)).symm.toIso)
      (by
        intro V W f
        ext g
        apply e.functor.map_injective
        change e.functor.map (e.fullyFaithfulFunctor.preimage (e.functor.map f.unop ≫ g)) =
          e.functor.map (f.unop ≫ e.fullyFaithfulFunctor.preimage g)
        rw [e.fullyFaithfulFunctor.map_preimage, Functor.map_comp,
          e.fullyFaithfulFunctor.map_preimage])
  exact Functor.isoWhiskerLeft e.functor.op a ≪≫ b

/-- A representative of the original total presheaf yields a representative of the original
slice presheaf with its exact projection to the fixed base. -/
theorem actualSliceRepresentable_of_totalRepresentable
    (F : (Over S)ᵒᵖ ⥤ Type u)
    (h : ((actualSliceOverYonedaEquiv S).inverse.obj F).left.IsRepresentable) :
    F.IsRepresentable := by
  let E := actualSliceOverYonedaEquiv S
  obtain ⟨X, ⟨r⟩⟩ := h.has_representation
  obtain ⟨q, e⟩ := actualOverYonedaRepresentingIso S (Functor.representableByEquiv r)
  exact ⟨Over.mk q, ⟨Functor.representableByEquiv.symm
    ((actualSliceOverYonedaRepresentableIso S (Over.mk q)).symm ≪≫
      E.functor.mapIso e ≪≫ E.counitIso.app F)⟩⟩

/-- A section over an original test map is exactly a total section with that same ground map. -/
def actualSliceOverYonedaPoints (F : (Over S)ᵒᵖ ⥤ Type u) (U : Over S) :
    let D := (actualSliceOverYonedaEquiv S).inverse.obj F
    F.obj (op U) ≃ {x : D.left.obj (op U.left) // D.hom.app _ x = U.hom} := by
  let E := actualSliceOverYonedaEquiv S
  let D := E.inverse.obj F
  let Z := (actualSliceYonedaCostructuredEquiv S).functor.obj U
  let e : F.obj (op U) ≃ OverPresheafAux.OverArrows D.hom Z.hom :=
    ((E.counitIso.app F).symm.app (op U)).toEquiv
  have hz : yonedaEquiv Z.hom = U.hom := by
    have hZ : Z.hom = yoneda.map U.hom := costructured_hom S U
    rw [hZ, yonedaEquiv_yoneda_map]
  refine e.trans (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · intro h
    exact h.app.trans hz
  · intro h
    exact ⟨h.trans hz.symm⟩

/-- Restrictions of a section over the base are the same restrictions of its total section. -/
theorem actualSliceOverYonedaPoints_map
    (F : (Over S)ᵒᵖ ⥤ Type u) {U V : Over S} (f : U ⟶ V) (x : F.obj (op V)) :
    let D := (actualSliceOverYonedaEquiv S).inverse.obj F
    (actualSliceOverYonedaPoints S F U (F.map f.op x)).val =
      D.left.map f.left.op (actualSliceOverYonedaPoints S F V x).val := by
  let E := actualSliceOverYonedaEquiv S
  have h := ConcreteCategory.congr_hom ((E.counitIso.app F).symm.hom.naturality f.op) x
  exact congrArg Subtype.val h

end WP.AlgebraicGeometry
