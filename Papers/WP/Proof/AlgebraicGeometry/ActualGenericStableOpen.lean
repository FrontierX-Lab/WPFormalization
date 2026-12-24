import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFamilies

/-! Stability on a principal localization of a pointed prestable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Over a Noetherian integral complex base, stability of the generic fibre
spreads to a nonempty principal open of that very base. -/
def ActualGenericStableOpen (g m : ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra ℂ B]
    (G : PointedPrestableFamily (Spec (CommRingCat.of B)) g m),
    HasFiniteGeometricAutomorphisms
      (cartesianPrestableFamily G (Spec.algebraMap B (FractionRing B))) →
    ∃ a : B, a ≠ 0 ∧ HasFiniteGeometricAutomorphisms
      (cartesianPrestableFamily G (Spec.algebraMap B (Localization.Away a)))

variable {S T : Scheme.{0}} {g m : ℕ} (G : PointedPrestableFamily S g m)

/-- The ordered automorphism group on an actual field fibre is finite. -/
abbrev ActualFibreFinite {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :=
  Finite (MarkedFamilyIso (pullback.snd G.projection y) (pullback.snd G.projection y)
    (fibreMarks G y) (fibreMarks G y))

theorem actualFibreFinite_cartesian_iff (v : T ⟶ S) {K : Type} [Field K]
    (y : Spec (CommRingCat.of K) ⟶ T) :
    ActualFibreFinite (cartesianPrestableFamily G v) y ↔ ActualFibreFinite G (y ≫ v) := by
  let e := iteratedCartesianMarkedIso G.projection v y G.marks G.section_eq
  constructor
  · intro h
    exact @Finite.of_injective _ _ h e.automorphismEquiv.symm e.automorphismEquiv.symm.injective
  · intro h
    exact @Finite.of_injective _ _ h e.automorphismEquiv e.automorphismEquiv.injective

theorem actualFibreFinite_of_stable_localization {B : Type} [CommRing B]
    (P : PointedPrestableFamily (Spec (CommRingCat.of B)) g m)
    (a : B) (h : HasFiniteGeometricAutomorphisms
      (cartesianPrestableFamily P (Spec.algebraMap B (Localization.Away a))))
    {K : Type} [Field K] [IsAlgClosed K] (w : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B))
    (hw : w (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen a) :
    ActualFibreFinite P w := by
  let r := Spec.algebraMap B (Localization.Away a)
  have hr : r.opensRange = PrimeSpectrum.basicOpen a :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) a
  have ht : Set.range w ⊆ Set.range r := by
    rintro _ ⟨z, rfl⟩
    change w z ∈ r.opensRange
    rw [hr, Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hw
  let t := IsOpenImmersion.lift r w ht
  have he : t ≫ r = w := IsOpenImmersion.lift_fac _ _ _
  exact he ▸ ((actualFibreFinite_cartesian_iff P r t).mp (h K t))

end WP.AlgebraicGeometry.MarkedCurves
