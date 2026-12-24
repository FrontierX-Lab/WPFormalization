import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalNeighbourhoodCoordinates

/-! The original scheme node neighbourhood of the actual closed fibre gives the relative
nodal diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- The original geometric node neighbourhood of a closed fibre of an actual affine flat family
gives the relative standard affine node diagram at that same original point. -/
theorem relativeNodeOriginalEtaleChart_of_affineNodeNeighbourhood_arbitraryBase
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [FinitePresentation R A] [Module.Flat R A] (m : Ideal R) [m.IsMaximal]
    (x : PrimeSpectrum (A ⧸ m.map (algebraMap R A))) :
    let K := R ⧸ m
    let V := A ⧸ m.map (algebraMap R A)
    letI : Field K := Ideal.Quotient.field m
    NodeNeighbourhood (Spec.map (CommRingCat.ofHom (algebraMap K V))) x →
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of A))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
        AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
        left y = PrimeSpectrum.comap (Ideal.Quotient.mk (m.map (algebraMap R A))) x ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) :=
            by
  intro K V c
  let : Field K := Ideal.Quotient.field m
  obtain ⟨U, _, _, _, _, _, u, b, hu, hb, hcoords⟩ :=
    nodeNeighbourhood_affineOriginalCoordinates x c
  obtain ⟨C, cRing, cAlg, h, Y, y, left, right, hc, hl, hr, hPoint, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_etaleFibreChart_arbitraryBase (A := A) m u b hb hcoords
  refine ⟨C, cRing, cAlg, h, Y, y, left, right, hc, hl, hr, ?_, hGround⟩
  rw [hPoint]
  change PrimeSpectrum.comap (Ideal.Quotient.mk (m.map (algebraMap R A)))
      (PrimeSpectrum.comap (algebraMap V U) u) = _
  rw [hu]

/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_affineNodeNeighbourhood
    {R A : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [FiniteType R A] [Module.Flat R A] (m : Ideal R) [m.IsMaximal]
    (x : PrimeSpectrum (A ⧸ m.map (algebraMap R A))) :
    let K := R ⧸ m
    let V := A ⧸ m.map (algebraMap R A)
    letI : Field K := Ideal.Quotient.field m
    NodeNeighbourhood (Spec.map (CommRingCat.ofHom (algebraMap K V))) x →
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
      (left : Y ⟶ Spec (CommRingCat.of A))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧
        AlgebraicGeometry.Etale left ∧ AlgebraicGeometry.Etale right ∧
        left y = PrimeSpectrum.comap (Ideal.Quotient.mk (m.map (algebraMap R A))) x ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
          right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) :=
  let : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  relativeNodeOriginalEtaleChart_of_affineNodeNeighbourhood_arbitraryBase m x

end WP.AlgebraicGeometry
