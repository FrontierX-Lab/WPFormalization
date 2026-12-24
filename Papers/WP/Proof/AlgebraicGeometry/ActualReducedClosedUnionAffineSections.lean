import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionQuotientPullback
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! On each actual affine open of a schematic union, the sections of
both closed parts and of their intersection form the closed-union square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

/-- Pull back the sections on an open through the actual map of the
closed subschemes determined by an inclusion of ideal sheaves. -/
def idealSheafClosedInclusion_app {I J : X.IdealSheafData} (h : I ≤ J) (U : X.Opens) :
    Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) ⟶ Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) :=
  (inclusion h).appLE (I.subschemeι ⁻¹ᵁ U) (J.subschemeι ⁻¹ᵁ U) (by
    rw [← Scheme.Hom.comp_preimage, inclusion_subschemeι])

private theorem appLE_congr_hom {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g)
    (U : B.Opens) (V : A.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V e' := by
  subst g
  rfl

/-- On the original ambient sections, restriction to the larger closed
ideal factors through the actual inclusion of closed subschemes. -/
@[reassoc] theorem subschemeι_app_inclusion {I J : X.IdealSheafData}
    (h : I ≤ J) (U : X.Opens) :
    I.subschemeι.app U ≫ idealSheafClosedInclusion_app h U = J.subschemeι.app U := by
  unfold idealSheafClosedInclusion_app
  rw [← Scheme.Hom.comp_appLE]
  exact (appLE_congr_hom (inclusion_subschemeι h) _ _ _ le_rfl).trans
    (J.subschemeι.appLE_eq_app)

private theorem quotientFactor_eq_closedInclusion {I J : X.IdealSheafData}
    (h : I ≤ J) (U : X.affineOpens) :
    CommRingCat.ofHom (Ideal.Quotient.factor (h U)) ≫ (J.subschemeObjIso U).inv =
      (I.subschemeObjIso U).inv ≫ idealSheafClosedInclusion_app h U := by
  have hEpi : Epi (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) :=
    ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  apply (cancel_epi (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))).mp
  rw [← Category.assoc, ← Category.assoc, ← I.subschemeι_app, subschemeι_app_inclusion]
  exact (J.subschemeι_app U).symm

/-- The two actual restriction maps and the two maps to the schematic
intersection form a pullback of affine sections. -/
theorem closedUnion_affineSections_isPullback (I J : X.IdealSheafData) (hIJ : I ⊓ J = ⊥)
    (U : X.affineOpens) :
    IsPullback (I.subschemeι.app U) (J.subschemeι.app U)
      (idealSheafClosedInclusion_app (le_sup_left : I ≤ I ⊔ J) U)
      (idealSheafClosedInclusion_app (le_sup_right : J ≤ I ⊔ J) U) := by
  have hu : I.ideal U ⊓ J.ideal U = ⊥ := by
    change (I ⊓ J).ideal U = ⊥
    rw [hIJ]
    rfl
  refine (reducedClosedUnion_quotient_isPullback (I.ideal U) (J.ideal U) hu).of_iso
    (Iso.refl _) (I.subschemeObjIso U).symm (J.subschemeObjIso U).symm
    ((I ⊔ J).subschemeObjIso U).symm ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, I.subschemeι_app]
    rfl
  · rw [Iso.refl_hom, Category.id_comp, J.subschemeι_app]
    rfl
  · exact quotientFactor_eq_closedInclusion le_sup_left U
  · exact quotientFactor_eq_closedInclusion le_sup_right U

end WP.AlgebraicGeometry.MarkedCurves
