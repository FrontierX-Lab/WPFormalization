import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericFiniteAutomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFamilies

/-! The exact geometric generic field fibre of the original marked
coefficient model is an actual stable family with its original markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {A R L : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R] [Field L] [Algebra A L]
    {X : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (hAL : Function.Injective (algebraMap A L))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin n → (Spec (CommRingCat.of A) ⟶ X)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = scalar A R ≫ m i)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j)))

/-- Construct the exact original generic pointed stable family over a
field inducing the original generic point. -/
def actualStableScalarModel_genericFieldFamily :
    StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n := by
  let a := scalar A L
  have hPt : a (IsLocalRing.closedPoint L) = (⊥ : PrimeSpectrum A) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap A L) (IsLocalRing.maximalIdeal L) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hAL]
  apply actualStableScalarModel_fieldFamily_at_image F (scalar A R) p hp E hE m hm hRead hD hSm a
  rw [hPt]
  exact actualInjectiveDomainSpecMap_generic_mem_range A R hAR

/-- The stable generic family carries the identical original Cartesian
scheme, projection and ordered sections. -/
theorem actualStableScalarModel_genericFieldFamily_comparison :
    let G := actualStableScalarModel_genericFieldFamily F hAR hAL p hp E hE m hm hRead hD hSm
    let a := scalar A L
    ∃ J : G.prestable.curve ≅ pullback p a,
      J.hom ≫ pullback.snd p a = G.prestable.projection ∧
        ∀ i, G.prestable.marks i ≫ J.hom ≫ pullback.fst p a = a ≫ m i := by
  refine ⟨Iso.refl _, Category.id_comp _, fun i => ?_⟩
  change cartesianMarks p (scalar A L) m hm i ≫ 𝟙 _ ≫ pullback.fst p (scalar A L) = _
  rw [Category.id_comp, cartesianMarks_fst]

end WP.AlgebraicGeometry.MarkedCurves
