import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionRingProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionFieldChange

/-! Evaluate original sections on a rational point of its open, compatibly with
restriction of the open and with the point coordinates of a finite reduced conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}}

/-- Evaluation on the literal sections of an open at its given rational point. -/
def actualRationalOpenSectionEvaluation (U : X.Opens)
    (p : Spec (CommRingCat.of K) ⟶ U.toScheme) : Γ(X, U) →+* K :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.comp (p.appTop.hom.comp U.topIso.inv.hom)

/-- The actual evaluation of a restricted section is evaluated at the composed point. -/
theorem actualRationalOpenSectionEvaluation_appLE (f : X ⟶ Y)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (p : Spec (CommRingCat.of K) ⟶ V.toScheme) (x : Γ(Y, U)) :
    actualRationalOpenSectionEvaluation V p (f.appLE U V h x) =
      actualRationalOpenSectionEvaluation U (p ≫ f.resLE U V h) x := by
  change (Scheme.ΓSpecIso _).hom (p.appTop (V.topIso.inv (f.appLE U V h x))) =
    (Scheme.ΓSpecIso _).hom ((p ≫ f.resLE U V h).appTop (U.topIso.inv x))
  rw [Scheme.Hom.comp_appTop]
  have hRes : (f.resLE U V h).appTop (U.topIso.inv x) =
      V.topIso.inv (f.appLE U V h x) := by
    change (f.resLE U V h).app ⊤ (U.topIso.inv x) = _
    rw [Scheme.Hom.resLE_app_top]
    change V.topIso.inv (f.appLE U V h (U.topIso.hom (U.topIso.inv x))) = _
    rw [show U.topIso.hom (U.topIso.inv x) = x from
      ConcreteCategory.congr_hom U.topIso.inv_hom_id x]
  exact congrArg (fun t => (Scheme.ΓSpecIso _).hom (p.appTop t)) hRes.symm

/-- Each coordinate of the original finite reduced conductor is its own rational evaluation. -/
theorem actualFiniteReducedOpenSectionRingProduct_apply
    [IsAlgClosed K] [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (U : X.Opens)
    (x : U.toScheme) (r : Γ(X, U)) :
    actualFiniteReducedOpenSectionRingProduct q U r x =
      (letI : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
       actualRationalOpenSectionEvaluation U
         (finiteReducedScheme_rationalPoint (U.ι ≫ q) x) r) :=
  rfl

/-- The section evaluation at an actual grounded rational point respects scalars. -/
def actualRationalOpenSectionEvaluationAlg (q : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (p : Spec (CommRingCat.of K) ⟶ U.toScheme) (h : p ≫ U.ι ≫ q = 𝟙 _) :
    letI : Algebra K Γ(X, U) := (openGroundConstants q U).hom.toAlgebra
    Γ(X, U) →ₐ[K] K := by
  letI : Algebra K Γ(X, U) := (openGroundConstants q U).hom.toAlgebra
  refine { __ := actualRationalOpenSectionEvaluation U p, commutes' := fun k => ?_ }
  change (Scheme.ΓSpecIso _).hom (p.appTop (U.topIso.inv (openGroundConstants q U k))) = k
  have hRestrict : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv =
      U.ι.appTop := by
    rw [Scheme.Opens.topIso_inv, ← CategoryTheory.Functor.map_comp]
    rfl
  have h₁ : (openGroundConstants q U) ≫ U.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (U.ι ≫ q).appTop := by
    rw [openGroundConstants, affineGroundConstants, Scheme.Hom.appLE, Category.assoc,
      Category.assoc, hRestrict, Scheme.Hom.comp_appTop]
  have h₁' : U.topIso.inv (openGroundConstants q U k) =
      (U.ι ≫ q).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k) :=
    ConcreteCategory.congr_hom h₁ k
  rw [h₁']
  have he : (U.ι ≫ q).appTop ≫ p.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
  change (Scheme.ΓSpecIso _).hom (((U.ι ≫ q).appTop ≫ p.appTop) ((Scheme.ΓSpecIso _).inv k)) = k
  rw [he, ConcreteCategory.id_apply]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id k

end WP.AlgebraicGeometry.MarkedCurves
