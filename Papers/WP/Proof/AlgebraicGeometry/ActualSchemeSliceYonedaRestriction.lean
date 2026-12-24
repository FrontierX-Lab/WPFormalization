import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Yoneda

/-! Restriction of original representable scheme-slice points along an actual base map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace WP.AlgebraicGeometry

variable {S T : Scheme.{u}} (f : T ⟶ S) [HasPullbacksAlong f]

/-- Restricting a representable slice functor really gives the original scheme pullback. -/
def actualSchemeSliceYonedaRestriction (X : Over S) :
    (Over.map f).op ⋙ yoneda.obj X ≅ yoneda.obj ((Over.pullback f).obj X) :=
  NatIso.ofComponents (fun V => ((Over.mapPullbackAdj f).homEquiv V.unop X).toIso) (by
    intro V W g
    ext h
    exact (Over.mapPullbackAdj f).homEquiv_naturality_left g.unop h)

/-- Comparing two original representatives on the exact same slice gives the unique original
scheme isomorphism over that base. -/
def actualSchemeSliceRepresentativeIso {F : (Over S)ᵒᵖ ⥤ Type u} {X Y : Over S}
    (e : yoneda.obj X ≅ F) (e' : yoneda.obj Y ≅ F) : X ≅ Y :=
  Yoneda.fullyFaithful.preimageIso (e ≪≫ e'.symm)

/-- The representative comparison maps Yoneda points by the original natural comparison. -/
theorem actualSchemeSliceRepresentativeIso_yoneda {F : (Over S)ᵒᵖ ⥤ Type u} {X Y : Over S}
    (e : yoneda.obj X ≅ F) (e' : yoneda.obj Y ≅ F) :
    yoneda.map (actualSchemeSliceRepresentativeIso e e').hom = e.hom ≫ e'.inv := by
  exact Yoneda.fullyFaithful.map_preimage (e.hom ≫ e'.inv)

end WP.AlgebraicGeometry
