import Papers.WP.Proof.AlgebraicGeometry.ActualAffineScalarPullbackComposition
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian

/-! The associator of the original scalar-changed total curves is an
isomorphism of the original families with all ordered marks. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R))

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private theorem scalarMap_comp :
    scalarMap S T ≫ scalarMap R S = scalarMap R T := by
  rw [show scalarMap S T ≫ scalarMap R S =
    Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) from rfl, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (IsScalarTower.algebraMap_apply R S T a).symm

/-- The actual scalar-change associator respects each ordered section
of any original marked family over the affine ground. -/
def actualMarkedScalarPullbackCompIso {n : ℕ} (s : Fin n → (Spec (CommRingCat.of R) ⟶ X))
    (hs : ∀ j, s j ≫ p = 𝟙 _) :
    MarkedFamilyIso (pullback.snd (pullback.snd p (scalarMap R S)) (scalarMap S T))
      (pullback.snd p (scalarMap R T))
      (cartesianMarks (pullback.snd p (scalarMap R S)) (scalarMap S T)
        (cartesianMarks p (scalarMap R S) s hs) (cartesianMarks_snd p (scalarMap R S) s hs))
      (cartesianMarks p (scalarMap R T) s hs) where
  iso := actualAffineScalarPullbackCompIso (S := S) (T := T) p
  hom_over := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
  marks j := by
    apply pullback.hom_ext
    · rw [Category.assoc, actualAffineScalarPullbackCompIso_fst, cartesianMarks_fst_assoc,
        cartesianMarks_fst, cartesianMarks_fst, ← Category.assoc, scalarMap_comp]
    · rw [Category.assoc, actualAffineScalarPullbackCompIso_snd,
        cartesianMarks_snd, cartesianMarks_snd]

end WP.AlgebraicGeometry.MarkedCurves
