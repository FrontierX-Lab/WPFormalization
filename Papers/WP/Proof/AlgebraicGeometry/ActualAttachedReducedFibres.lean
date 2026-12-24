import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchFamily

/-! Reducedness over an integral base via the schematically dense generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

open WP.Geometry.Prestable

theorem generic_dense (R : Type) [CommRing R] [IsDomain R] (K : Type) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsSchemeTheoreticallyDominant (Spec.algebraMap R K) := by
  let u := CommRingCat.ofHom (algebraMap R K)
  have h : IsDominant (Spec.map u) := by
    apply isDominant_of_of_appTop_injective
    intro x y e
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).1
    apply IsFractionRing.injective R K
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ u) x =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ u) y
    rw [← Scheme.ΓSpecIso_naturality]
    exact congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom e
  exact IsSchemeTheoreticallyDominant.of_isDominant (Spec.map u)

theorem reduced_total {R : Type} [CommRing R] [IsDomain R]
    (r : Z ⟶ Spec (CommRingCat.of R)) [Flat r]
    (h : ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      IsReduced (pullback r y)) : IsReduced Z := by
  let y := Spec.algebraMap R (FractionRing R)
  let _ := generic_dense R (FractionRing R)
  let _ := h _ y
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst r y)

theorem reduced_change [GeometricallyReduced p] [GeometricallyReduced q]
    {r : Z ⟶ S} (D : Gluing p q a b r i j)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) : IsReduced (pullback r y) := by
  let _ : IsReduced (pullback p y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (.of_hasPullback _ _)
  let _ : IsReduced (pullback q y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (.of_hasPullback _ _)
  exact (D.change y).isReduced

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
