import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedPrestableFamilyAtGenericOpen

/-! The original marked generic open can be taken over one actual
principal localization of the ground coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

set_option maxHeartbeats 1400000 in
-- Use the same original affine principal open for every field fibre and ordered section.
/-- Over a nonzero principal localization of the integral original
coefficient ring, the literal pullback is a pointed prestable family. -/
theorem exists_actualStableScalarPointedModel_prestableAway
    (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] {R : Type} [CommRing R] [Algebra A R]
    {X : Scheme.{0}} {g n : ℕ} (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin (n + 1) → (Spec (CommRingCat.of A) ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j))) :
    ∃ c : A, c ≠ 0 ∧
      let f := scalar A (Localization.Away c)
      ∃ (G : PointedPrestableFamily (Spec (CommRingCat.of (Localization.Away c))) g (n + 1))
        (I : G.curve ≅ pullback f p), I.hom ≫ pullback.fst f p = G.projection ∧
          ∀ j, G.marks j ≫ I.hom ≫ pullback.snd f p = f ≫ m j := by
  obtain ⟨W, hW, hG⟩ := exists_actualStableScalarPointedModel_prestableOpen A K L b F hAR
    p hp E hE (m 0) (hm 0)
  obtain ⟨_, ⟨c, rfl⟩, hC, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hW W.isOpen
  have hc : c ≠ 0 := by
    intro h
    subst c
    simp at hC
  let f := scalar A (Localization.Away c)
  have hF (J : Type) [Field J] (y : Spec (CommRingCat.of J) ⟶ Spec
      (CommRingCat.of (Localization.Away c))) :
      Nonempty (PrestableFieldFibre (pullback.snd p (y ≫ f)) g) := by
    apply hG J
    apply hSub
    have hRange : (y ≫ f) (IsLocalRing.closedPoint J) ∈ Set.range f :=
      ⟨y (IsLocalRing.closedPoint J), rfl⟩
    change (y ≫ f) (IsLocalRing.closedPoint J) ∈
      Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away c))) at hRange
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away c) c] at hRange
    exact hRange
  let G := actualPointedPrestableFamily_of_scalarFieldFibres f p hp m hm hD hSm hF
  refine ⟨c, hc, G, Iso.refl _, Category.id_comp _, fun j ↦ ?_⟩
  change actualScalarSection f p (m j) (hm j) ≫ 𝟙 _ ≫ pullback.snd f p = f ≫ m j
  rw [Category.id_comp, actualScalarSection_snd]

end WP.AlgebraicGeometry.MarkedCurves
