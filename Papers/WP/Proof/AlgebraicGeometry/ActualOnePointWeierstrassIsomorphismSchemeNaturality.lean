import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassIsomorphismScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassIsomorphismNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualSpecAlgebraPointsNaturality

/-! The affine isomorphism scheme represents the original arrows naturally on affine tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  (A B A' B' : R)

private abbrev Q := actualWeierstrassRescaleCoordinateRing A B A' B'

private abbrev Point (U : Type) [CommRing U] [Algebra R U] :=
  {f : Spec (CommRingCat.of U) ⟶ Spec (CommRingCat.of (Q A B A' B')) //
    f ≫ actualMarkedCubicIsomorphismStructure A B A' B' = Spec.algebraMap R U}

/-- The same affine scheme point after pulling it back along the true scalar map. -/
def actualMarkedCubicIsomorphismScheme_pointScalarChange (g : S →ₐ[R] T)
    (f : Point A B A' B' S) : Point A B A' B' T :=
  ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f.val, by
    rw [Category.assoc, f.property, actualSpecMap_algHom_over g]⟩

/-- The scheme point bijection commutes with actual base change of the original marked arrow. -/
theorem actualMarkedCubicIsomorphismScheme_points_naturality
    (g : S →ₐ[R] T) (f : Point A B A' B' S)
    (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S))
    (k₂ : IsUnit (2 : T)) (k₃ : IsUnit (3 : T)) :
    originalMarkedCubicIsoCongr (g.commutes A) (g.commutes B) (g.commutes A') (g.commutes B')
      (markedCubicIsoScalarChangeOfHom g.toRingHom
        (actualMarkedCubicIsomorphismScheme_points A B A' B' h₂ h₃ f)) =
      actualMarkedCubicIsomorphismScheme_points A B A' B' k₂ k₃
        (actualMarkedCubicIsomorphismScheme_pointScalarChange A B A' B' g f) := by
  change originalMarkedCubicIsoCongr (g.commutes A) (g.commutes B) (g.commutes A') (g.commutes B')
      (markedCubicIsoScalarChangeOfHom g.toRingHom
        (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃
          (Spec.homEquivAlgHom f))) =
    actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' k₂ k₃
      (Spec.homEquivAlgHom (actualMarkedCubicIsomorphismScheme_pointScalarChange A B A' B' g f))
  rw [show Spec.homEquivAlgHom
      (actualMarkedCubicIsomorphismScheme_pointScalarChange A B A' B' g f) =
      g.comp (Spec.homEquivAlgHom f) from actualSpecHomEquivAlgHom_precompose g f]
  exact actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_naturality
    A B A' B' g (Spec.homEquivAlgHom f) h₂ h₃ k₂ k₃

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
