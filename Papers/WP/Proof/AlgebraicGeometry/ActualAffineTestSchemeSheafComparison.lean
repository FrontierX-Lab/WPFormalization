import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-! Genuine affine Zariski tests determine a sheaf of points on the scheme slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

universe u

namespace WP.AlgebraicGeometry

/-- The actual objects of the scheme slice whose source scheme is affine. -/
def actualAffineTestsOver (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun T => IsAffine T.left

/-- Every scheme over the fixed base has its original affine open cover in the slice. -/
instance actualAffineTestsOver_isCoverDense (S : Scheme.{u}) :
    (actualAffineTestsOver S).ι.IsCoverDense (Scheme.zariskiTopology.over S) where
  is_cover T := by
    let U := T.left.affineCover
    let V (i : U.I₀) : Over S := Over.mk (U.f i ≫ T.hom)
    let v (i : U.I₀) : V i ⟶ T := Over.homMk (U.f i)
    have hcover : Sieve.ofArrows V v ∈ (Scheme.zariskiTopology.over S) T := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact U.mem_grothendieckTopology
    refine (Scheme.zariskiTopology.over S).superset_covering ?_ hcover
    intro W f hf
    obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hf
    let Y : (actualAffineTestsOver S).FullSubcategory :=
      ⟨V i, Scheme.isAffine_affineCover T.left i⟩
    exact ⟨⟨Y, g, v i, rfl⟩⟩

/-- A natural equality of points on all affine tests promotes to an isomorphism of the actual
Zariski sheaves on all schemes over the same fixed base. -/
def actualSchemeSliceSheafIso_of_affineTests {S : Scheme.{u}}
    (F G : Sheaf (Scheme.zariskiTopology.over S) (Type u))
    (e : (actualAffineTestsOver S).ι.op ⋙ F.obj ≅
      (actualAffineTestsOver S).ι.op ⋙ G.obj) : F.obj ≅ G.obj :=
  Functor.IsCoverDense.presheafIso e

/-- To identify a representing scheme with an actual sheaf on the slice, it suffices to give the
natural affine-test isomorphism to that scheme's ordinary Yoneda points. -/
def actualSchemeSliceRepresentable_of_affineTests {S : Scheme.{u}} (X : Over S)
    (F : Sheaf (Scheme.zariskiTopology.over S) (Type u))
    (e : (actualAffineTestsOver S).ι.op ⋙ yoneda.obj X ≅
      (actualAffineTestsOver S).ι.op ⋙ F.obj) : F.obj.RepresentableBy X := by
  let Y := (Scheme.zariskiTopology.over S).yoneda.obj X
  have e' : (actualAffineTestsOver S).ι.op ⋙ Y.obj ≅
      (actualAffineTestsOver S).ι.op ⋙ F.obj := e
  exact Functor.representableByEquiv.symm (actualSchemeSliceSheafIso_of_affineTests Y F e')

end WP.AlgebraicGeometry
