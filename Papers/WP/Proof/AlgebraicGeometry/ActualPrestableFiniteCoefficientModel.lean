import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedPrestableModelStratum
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableFiniteCoefficientModel

/-! Prestable finite coefficient models for arbitrary marking counts, including zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

set_option maxHeartbeats 1400000 in
-- Keep every original marked section and its actual smooth neighbourhood on the same pullback.
/-- Assemble a pointed prestable family on the literal pullback, retaining
its original proper, flat, nodal, and ordered marking data. -/
private def prestableOfFibres
    {S T X : Scheme.{0}} {g n : ℕ} (v : T ⟶ S) (p : X ⟶ S)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (m : Fin n → (S ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j)))
    (hF : ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ T),
      Nonempty (PrestableFieldFibre (pullback.snd p (y ≫ v)) g)) :
    PointedPrestableFamily T g n := by
  let q := pullback.fst v p
  let s (j : Fin n) := actualScalarSection v p (m j) (hm j)
  let : GeometricallyReduced p := geometricallyReduced_of_actualNodalFieldFibres p hp
  have hComp {E : Type} [Field E] (y : Spec (CommRingCat.of E) ⟶ T) :
      IsPullback (pullback.fst q y ≫ pullback.snd v p) (pullback.snd q y) p (y ≫ v) :=
    (IsPullback.of_hasPullback q y).paste_horiz (IsPullback.of_hasPullback v p).flip
  have hC (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ T) :
      ConnectedSpace ↥(pullback q y) := by
    let : Nonempty ↥(pullback p (y ≫ v)) := actualPrestableFieldFibre_nonempty (hF E y).some
    have h := actualFieldScheme_connected_of_groundConstants_surjective (pullback.snd p (y ≫ v))
      (hF E y).some.constants.surjective
    exact (hComp y).isoPullback.hom.homeomorph.connectedSpace_iff.mpr h
  have hRange (j : Fin n) : Set.range (s j) = (pullback.snd v p) ⁻¹' Set.range (m j) := by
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

set_option maxHeartbeats 2350000 in
-- The comparison keeps the original curve and marks through both actual coefficient changes.
/-- Every original stable family, including an unmarked one, over an arbitrary
complex algebra has an actual pointed prestable model over a finitely
generated complex subalgebra. The projection and ordered sections pull
back to the original ones. -/
theorem exists_actualPrestableFiniteCoefficientModel (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (v : Finset R) (G : PointedPrestableFamily (stageSpec ℂ R v) g n)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) G.projection),
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
        ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R v ≫ G.marks j := by
  obtain ⟨w, Y, p, E, m, hFlat, hFP, hProper, hNodal, _, hE, hm, hRead, hD, hSm⟩ :=
    exists_actualStableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel R F
  let : Flat p := hFlat
  let : LocallyOfFinitePresentation p := hFP
  let : IsProper p := hProper
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let q := baseMap ℂ R w
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  let b := Spec.algebraMap ℂ A
  obtain ⟨W, hW, hImage, hGood⟩ := exists_constructibleImageCover (algebraMap A R)
    (actualPrestableModelFieldLocus p g) (fun x =>
      exists_actualUnmarkedPrestableModel_constructibleStratum (A := A) F q p E hE b hNodal
        _ ⟨x, rfl⟩)
  obtain ⟨v, h, hV⟩ := exists_actualFiniteCoefficientStage_constructibleCover ℂ R w W hW hImage
  let B := affineFiniteCoefficientAlgebra ℂ R v
  let φ : A →+* B := (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
  let u := Spec.map (CommRingCat.ofHom φ)
  have hU : baseMap ℂ R v ≫ u = q := (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE h).op)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement (baseMap ℂ R v) u q hU p
    F.prestable.projection E hE F.prestable.marks F.prestable.section_eq m hm hRead
  have hF (K : Type) [Field K] (z : Spec (CommRingCat.of K) ⟶ stageSpec ℂ R v) :
      Nonempty (PrestableFieldFibre (pullback.snd p (z ≫ u)) g) := by
    have hx : (z ≫ u) (IsLocalRing.closedPoint K) ∈ actualPrestableModelFieldLocus p g := by
      change PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint K)) ∈
        actualPrestableModelFieldLocus p g
      exact hGood _ (hV (z (IsLocalRing.closedPoint K)))
    exact hx K (z ≫ u) rfl
  let G := prestableOfFibres u p hNodal m hm hD hSm hF
  exact ⟨v, G, E', hE', hRead'⟩

end WP.AlgebraicGeometry.MarkedCurves
