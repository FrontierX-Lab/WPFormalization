import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricLogarithmicSpecialDivisorComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeGeometricOrderedCechAllPrimes

/-! The two normalized line comparisons on every actual geometric prime of a stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualComponentList {K : Type} [Field K] {g n : ℕ}
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ IrreducibleComponent G.prestable.curve) := by
  let q := G.prestable.projection
  let X := G.prestable.curve
  let : IsProper q := G.prestable.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : GeometricallyConnected q := G.prestable.connected
  let : Surjective q := inferInstance
  obtain ⟨x, _⟩ := q.surjective (IsLocalRing.closedPoint K)
  let C := IrreducibleComponent X
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Fintype C := Fintype.ofFinite C
  have hCard : 0 < Fintype.card C := Fintype.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hCard)
  exact ⟨m, ⟨(finCongr hm.symm).trans (Fintype.equivFin C).symm⟩⟩

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev Z := Spec (CommRingCat.of R)
private abbrev k (z : Z (R := R)) := AlgebraicClosure z.asIdeal.ResidueField

/-- Both normalized comparisons at every geometric prime come from the original pulled-back
family. The index is the finite set of its actual irreducible components. -/
theorem actualStablePrimeGeometricNormalizedComparisons_of_original
    (hChar : ∀ z : Z (R := R), CharZero (k z)) :
    ActualStablePrimeGeometricNormalizedComparisons F hChar := by
  intro z
  let : CharZero (k z) := hChar z
  let G := cartesianStableFamily F (actualRankOnePrimeGeometricBase (R := R) z)
  obtain ⟨m, ⟨e⟩⟩ := actualComponentList G
  refine ⟨m, e, actualStableNormalizedCanonicalConductorComparison G e, ⟨?_⟩⟩
  exact actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original G e

/-- For each prime, sufficiently high powers of the original logarithmic line have exact
positive ordered Čech complex on its actual geometric fibre. -/
theorem exists_actualStablePrimeGeometricOrderedCech_all_positiveExact_of_original
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (hRange : 2 < 2 * g + n) (hChar : ∀ z : Z (R := R), CharZero (k z)) :
    ∃ m : Z (R := R) → ℕ, ∀ z d, m z ≤ d →
      actualOrderedCechPositiveExact
        (actualRankOnePrimeGeometricOrderedCech F.prestable.projection
          (fun i : Fin A.size => (A.opens i).val) A.frame A.covers z d) :=
  exists_actualStablePrimeGeometricOrderedCech_all_positiveExact F A hRange hChar
    (actualStablePrimeGeometricNormalizedComparisons_of_original F hChar)

/-- The actual characteristic-zero structure on the geometric residue field is induced by
the original rational base algebra and the original residue homomorphism. -/
theorem actualStablePrimeGeometricResidue_charZero [Algebra ℚ R]
    (z : Z (R := R)) : CharZero (k z) := by
  let f := (algebraMap R z.asIdeal.ResidueField).comp (algebraMap ℚ R)
  let : Algebra ℚ (k z) := ((algebraMap z.asIdeal.ResidueField (k z)).comp f).toAlgebra
  exact algebraRat.charZero (k z)

/-- On a rational affine base, every original geometric prime has the genuine eventual
positive Čech exactness, using the original normalized components and markings. -/
theorem exists_actualStableRationalPrimeGeometricOrderedCech_all_positiveExact
    [Algebra ℚ R] (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (hRange : 2 < 2 * g + n) :
    ∃ m : Z (R := R) → ℕ, ∀ z d, m z ≤ d →
      actualOrderedCechPositiveExact
        (actualRankOnePrimeGeometricOrderedCech F.prestable.projection
          (fun i : Fin A.size => (A.opens i).val) A.frame A.covers z d) :=
  exists_actualStablePrimeGeometricOrderedCech_all_positiveExact_of_original F A hRange
    actualStablePrimeGeometricResidue_charZero

private abbrev schemeResidue (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev toResidue (z : Z (R := R)) := (Z (R := R)).fromSpecResidueField z
private abbrev geometricMap (z : Z (R := R)) :=
  Spec.algebraMap (schemeResidue z) (AlgebraicClosure (schemeResidue z))
private abbrev geometricFamily (z : Z (R := R)) :=
  cartesianStableFamily (cartesianStableFamily F (toResidue z)) (geometricMap z)

/-- The actual geometric fibres in the original relative-positive-cover descent, indexed by
scheme residue points, have the genuine normalized logarithmic affine positive cover. -/
theorem actualStableRationalGeometricFibresLogProj_hasAffinePositiveCover
    [Algebra ℚ R] (hRange : 2 < 2 * g + n) (z : Z (R := R)) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase (geometricFamily F z)
      (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z)) := by
  let f := (Spec.preimage (toResidue z)).hom
  let i := (algebraMap (schemeResidue z) (AlgebraicClosure (schemeResidue z))).comp f
  let : Algebra ℚ (AlgebraicClosure (schemeResidue z)) :=
    (i.comp (algebraMap ℚ R)).toAlgebra
  let : CharZero (AlgebraicClosure (schemeResidue z)) :=
    algebraRat.charZero (AlgebraicClosure (schemeResidue z))
  let G := geometricFamily F z
  let A := actualStableLogarithmicFiniteFrames_arbitraryBase G
  obtain ⟨m, ⟨e⟩⟩ := actualComponentList G
  exact actualStableGeometricLogarithmicProj_affinePositiveCover_of_normalizedComparisons
    G e A hRange (actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original G e)

end WP.AlgebraicGeometry.MarkedCurves
