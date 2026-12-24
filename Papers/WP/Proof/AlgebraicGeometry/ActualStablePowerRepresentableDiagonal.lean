import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerMarkedRepresentative
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerPresentationChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalLocalRepresentatives

/-! The original stable marked isomorphism sheaf over a complex scheme.
The two principal localizations are chosen in order, with the first system
of projective presentations preserved at the second localization. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

private def represented {S : Scheme.{0}} (F H : StableMarkedCurveFamily S g n) : Prop :=
  ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F H).obj.RepresentableBy Y) ∧
    IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom

section Affine

variable {R : Type} [CommRing R] (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private theorem byPrincipal
    (h : ∀ z : Spec (CommRingCat.of R), ∃ r : R, r ∉ z.asIdeal ∧
      represented (cartesianStableFamily F (Spec.algebraMap R (Localization.Away r)))
        (cartesianStableFamily H (Spec.algebraMap R (Localization.Away r)))) :
    represented F H := by
  choose r hr hrep using h
  let f (z : Spec (CommRingCat.of R)) := Spec.algebraMap R (Localization.Away (r z))
  have hc (z : Spec (CommRingCat.of R)) : ∃ i, z ∈ Set.range (f i) := by
    refine ⟨z, ?_⟩
    change z ∈ (f z).opensRange
    rw [show (f z).opensRange = PrimeSpectrum.basicOpen (r z) from
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) (r z)]
    exact hr z
  let U : (Spec (CommRingCat.of R)).OpenCover := Scheme.Cover.mkOfCovers
    (Spec (CommRingCat.of R)) (fun z => Spec (CommRingCat.of (Localization.Away (r z))))
    f hc (fun z => Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of R) (r z))
  exact exists_actualStableMarkedIsomorphism_of_localRepresentatives F H U hrep

variable [Algebra ℂ R]

private theorem firstPresented (hRange : 2 < 2 * g + n)
    (hF : ActualStablePowerPresentations F 2) :
    represented F H := by
  apply byPrincipal
  intro z
  obtain ⟨r, hr, hH⟩ :=
    exists_actualStableComplexPower_principalOpenUniformIdempotents H hRange z
  let : Algebra ℂ (Localization.Away r) :=
    ((algebraMap R (Localization.Away r)).comp (algebraMap ℂ R)).toAlgebra
  refine ⟨r, hr, ?_⟩
  exact exists_actualStableMarkedRepresentative_of_presentations _ _ hRange
    (actualStablePowerPresentations_baseChange F (D := Localization.Away r) hF) hH

/-- The original marked diagonal has an affine finite-type representative over
the spectrum of every complex algebra in the stable range. -/
theorem exists_actualStableMarkedRepresentative_overComplexAlgebra (hRange : 2 < 2 * g + n) :
    ∃ Y : Over (Spec (CommRingCat.of R)),
      Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F H).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom := by
  apply byPrincipal
  intro z
  obtain ⟨r, hr, hF⟩ :=
    exists_actualStableComplexPower_principalOpenUniformIdempotents F hRange z
  let : Algebra ℂ (Localization.Away r) :=
    ((algebraMap R (Localization.Away r)).comp (algebraMap ℂ R)).toAlgebra
  exact ⟨r, hr, firstPresented _ _ hRange hF⟩

end Affine

/-- Representability and the unramified, quasi-finite affine diagonal over
every complex scheme, for the given two original stable marked families. -/
theorem exists_actualStableMarkedRepresentative_overComplexScheme
    {S : Scheme.{0}} (F H : StableMarkedCurveFamily S g n)
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (hRange : 2 < 2 * g + n) :
    ∃ Y : Over S,
      Nonempty ((actualStableMarkedIsomorphismFppfSheaf F H).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom ∧ FormallyUnramified Y.hom ∧
      LocallyQuasiFinite Y.hom := by
  let U := S.affineOpenCover
  have h (i : U.I₀) : represented (cartesianStableFamily F (U.f i))
      (cartesianStableFamily H (U.f i)) := by
    let hR : Algebra ℂ (U.X i) := (Spec.preimage (U.f i ≫ p)).hom.toAlgebra
    exact @exists_actualStableMarkedRepresentative_overComplexAlgebra g n (U.X i) _
      (cartesianStableFamily F (U.f i)) (cartesianStableFamily H (U.f i)) hR hRange
  obtain ⟨Y, ⟨e⟩, ha, ht⟩ :=
    exists_actualStableMarkedIsomorphism_of_localRepresentatives F H U.openCover h
  let _ : IsAffineHom Y.hom := ha
  let _ : LocallyOfFiniteType Y.hom := ht
  let q := p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
  exact ⟨Y, ⟨e⟩, ha, ht, actualStableMarkedAffineDiagonal_overScheme F H q Y e⟩

end WP.AlgebraicGeometry.MarkedCurves
