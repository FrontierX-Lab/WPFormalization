import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelPrestableOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFlatSmoothProperCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected

/-! Assemble the actual pointed prestable family from the original scheme,
its ordered sections, and the geometric field fibres on the actual open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

set_option maxHeartbeats 1400000 in
-- Keep every original marked section and its actual smooth neighbourhood on the same pullback.
/-- Assemble a pointed prestable family on the literal pullback, retaining
its original proper, flat, nodal, and ordered marking data. -/
def actualPointedPrestableFamily_of_scalarFieldFibres
    {S T X : Scheme.{0}} {g n : ℕ} (v : T ⟶ S) (p : X ⟶ S)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (m : Fin (n + 1) → (S ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j)))
    (hF : ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ T),
      Nonempty (PrestableFieldFibre (pullback.snd p (y ≫ v)) g)) :
    PointedPrestableFamily T g (n + 1) := by
  let q := pullback.fst v p
  let s (j : Fin (n + 1)) := actualScalarSection v p (m j) (hm j)
  let : GeometricallyReduced p := geometricallyReduced_of_actualNodalFieldFibres p hp
  have hComp {E : Type} [Field E] (y : Spec (CommRingCat.of E) ⟶ T) :
      IsPullback (pullback.fst q y ≫ pullback.snd v p) (pullback.snd q y) p (y ≫ v) :=
    (IsPullback.of_hasPullback q y).paste_horiz (IsPullback.of_hasPullback v p).flip
  have hC (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ T) :
      ConnectedSpace ↥(pullback q y) := by
    let a : Spec (CommRingCat.of E) ⟶ pullback p (y ≫ v) :=
      pullback.lift ((y ≫ v) ≫ m 0) (𝟙 _) (by simp [Category.assoc, hm])
    let : Nonempty ↥(pullback p (y ≫ v)) := ⟨a (IsLocalRing.closedPoint E)⟩
    have h := actualFieldScheme_connected_of_groundConstants_surjective (pullback.snd p (y ≫ v))
      (hF E y).some.constants.surjective
    exact (hComp y).isoPullback.hom.homeomorph.connectedSpace_iff.mpr h
  have hRange (j : Fin (n + 1)) : Set.range (s j) = (pullback.snd v p) ⁻¹' Set.range (m j) := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      (Scheme.image_preimage_eq_of_isPullback (actualScalarSection_isPullback v p (m j) (hm j)).flip
        (Set.univ : Set S))
  exact {
    curve := pullback v p
    projection := q
    proper := inferInstanceAs (IsProper (pullback.fst v p))
    flat := inferInstanceAs (Flat (pullback.fst v p))
    lfp := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst v p))
    connected := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr hC⟩
    reduced := inferInstanceAs (GeometricallyReduced (pullback.fst v p))
    geometricFibres := fun E _ y => prestableFieldFibre_of_iso ((hF E y).some)
      (hComp y).isoPullback (hComp y).isoPullback_hom_snd
    marks := s
    section_eq := fun j => actualScalarSection_fst v p (m j) (hm j)
    disjoint := fun j k hjk => by
      change Disjoint (Set.range (s j)) (Set.range (s k))
      rw [hRange, hRange]
      exact (hD hjk).preimage _
    smoothMarks := fun j => actualScalarSection_smoothNeighbourhood v p (m j) (hm j) (hSm j).some }

set_option maxHeartbeats 1300000 in
-- The finite marked coefficient family on the open is the original Cartesian scheme and sections.
/-- A genuine generic open of the original pointed stable coefficient model
carries its actual proper flat pointed prestable family of the original genus. -/
theorem exists_actualStableScalarPointedModel_prestableFamilyOpen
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
    ∃ W : (Spec (CommRingCat.of A)).Opens, (⊥ : PrimeSpectrum A) ∈ W ∧
      ∃ (G : PointedPrestableFamily W.toScheme g (n + 1)) (I : G.curve ≅ pullback W.ι p),
        I.hom ≫ pullback.fst W.ι p = G.projection ∧
          ∀ j, G.marks j ≫ I.hom ≫ pullback.snd W.ι p = W.ι ≫ m j := by
  obtain ⟨W, hW, hG⟩ := exists_actualStableScalarPointedModel_prestableOpen A K L b F hAR
    p hp E hE (m 0) (hm 0)
  let H := fun (J : Type) [Field J] (y : Spec (CommRingCat.of J) ⟶ W.toScheme) =>
    hG J (y ≫ W.ι) (y (IsLocalRing.closedPoint J)).property
  let G := actualPointedPrestableFamily_of_scalarFieldFibres W.ι p hp m hm hD hSm H
  refine ⟨W, hW, G, Iso.refl _, Category.id_comp _, ?_⟩
  intro j
  change actualScalarSection W.ι p (m j) (hm j) ≫ 𝟙 _ ≫ pullback.snd W.ι p = W.ι ≫ m j
  rw [Category.id_comp, actualScalarSection_snd]

end WP.AlgebraicGeometry.MarkedCurves
