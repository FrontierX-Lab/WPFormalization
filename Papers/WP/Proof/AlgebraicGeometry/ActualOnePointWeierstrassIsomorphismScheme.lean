import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRepresentableIsomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassPuncturedFiniteUnramifiedDiagonal
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! The actual scheme representing marked short cubic isomorphisms on the affine base. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] (A B A' B' : R)

private abbrev IsomRing := actualWeierstrassRescaleCoordinateRing A B A' B'

/-- The morphism from the actual marked isomorphism scheme to its common affine base. -/
def actualMarkedCubicIsomorphismStructure :
    Spec (CommRingCat.of (IsomRing A B A' B')) ⟶ Spec (CommRingCat.of R) :=
  Spec.algebraMap R (IsomRing A B A' B')

variable {S : Type} [CommRing S] [Algebra R S]

/-- Points of the actual isomorphism scheme over an affine scalar base
are the marked isomorphisms of the original scalar-changed projective cubics. -/
def actualMarkedCubicIsomorphismScheme_points (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S)) :
    {f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (IsomRing A B A' B')) //
      f ≫ actualMarkedCubicIsomorphismStructure A B A' B' = Spec.algebraMap R S} ≃
      MarkedCubicIso S (algebraMap R S A) (algebraMap R S B) (algebraMap R S A')
        (algebraMap R S B') :=
  Spec.homEquivAlgHom.trans (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃)

/-- The original marked isomorphism scheme is finite and formally unramified
over the common coefficient base for both punctured families. -/
theorem actualMarkedCubicIsomorphismStructure_finite_formallyUnramified
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
    (h' : ∀ I : Ideal R, I.IsPrime → ¬ (A' ∈ I ∧ B' ∈ I))
    (h₁₂ : IsUnit (12 : R)) :
    IsFinite (actualMarkedCubicIsomorphismStructure A B A' B') ∧
      FormallyUnramified (actualMarkedCubicIsomorphismStructure A B A' B') := by
  obtain ⟨hFinite, hUnramified⟩ :=
    actualWeierstrassRescaleCoordinateRing_finiteUnramified_punctured A B A' B' h h' h₁₂
  let T := IsomRing A B A' B'
  let : Algebra.Unramified R T := hUnramified
  constructor
  · change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R T)))
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr hFinite
  · change FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap R T)))
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    exact RingHom.formallyUnramified_algebraMap.mpr inferInstance

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
