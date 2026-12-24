import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicMapDescent
import Papers.WP.Proof.Geometry.ActualRelativeProjectiveLineGenericComparison

/-! The original glued marked curve reduces whole-map descent to the
two-chart generic comparison on its actual common relative curve. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry.GlobalFourMarked WP.Geometry.SmoothParameterChanges

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The original smooth common base is the localization away from `t(t-1)`. -/
theorem markedLogCommonBase_isDomain : IsDomain (BaseRing K) :=
  IsLocalization.Away.isDomain (BaseRing K) (mul_ne_zero X_ne_zero (by
    simpa only [map_one] using (monic_X_sub_C (1 : K)).ne_zero))

attribute [local instance] markedLogCommonBase_isDomain

/-- The actual common relative line enters the original conic via its own
normalization, before applying the supplied morphism on that conic. -/
def originalLogarithmicCommonMap {Y : Scheme}
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y)) (i : Fin 3) :
    SmoothBaseP1.Line K ⟶ Y :=
  (normalization K i).inv ≫ Prestable.familyToOriginal K (toMarkedBase K i) ≫ f i

theorem originalLogarithmicCommonMap_agree {Y : Scheme} [Y.IsSeparated]
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y))
    (h : ∀ i, RelativeP1.genericRelativeLineProbe K (BaseRing K) (SmoothBaseP1.parameterMap K) ≫
      originalLogarithmicCommonMap K f i =
      RelativeP1.genericRelativeLineProbe K (BaseRing K) (SmoothBaseP1.parameterMap K) ≫
        originalLogarithmicCommonMap K f 0) (i : Fin 3) :
    conicEmbedding K i ≫ f i = conicEmbedding K 0 ≫ f 0 := by
  have hg := RelativeP1.relativeLine_hom_ext_of_generic K (BaseRing K)
    (SmoothBaseP1.parameterMap K) (h i)
  simpa only [originalLogarithmicCommonMap, conicEmbedding, ThreePatchTransitions.transition,
    Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    congrArg (fun t => (normalization K 0).hom ≫ t) hg

/-- The whole morphism on the original four-marked family, from the exact
generic comparison of the original local morphisms. -/
def actualLogarithmicMapDescendOfGeneric {Y : Scheme} [Y.IsSeparated]
    (f : Fin 3 → (ProjectiveMarkedSmoothing.Family K ⟶ Y))
    (h : ∀ i, RelativeP1.genericRelativeLineProbe K (BaseRing K) (SmoothBaseP1.parameterMap K) ≫
      originalLogarithmicCommonMap K f i =
      RelativeP1.genericRelativeLineProbe K (BaseRing K) (SmoothBaseP1.parameterMap K) ≫
        originalLogarithmicCommonMap K f 0) : Total K ⟶ Y :=
  actualLogarithmicMapDescend K f (originalLogarithmicCommonMap_agree K f h)

end WP.Geometry.GlobalConormal
