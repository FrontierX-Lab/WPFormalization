import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedGeometricStabilityDescent

/-! The actual pulled-back model over a field in the original image is
a stable marked family, with the original model sections in order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def actualCartesianSmoothMarkNeighbourhood
    {S Y T : Scheme.{0}} {n : ℕ}
    (p : Y ⟶ S) (v : T ⟶ S) (s : Fin n → (S ⟶ Y))
    (hs : ∀ j, s j ≫ p = 𝟙 S) (j : Fin n) (N : SmoothSectionNeighbourhood p (s j)) :
    SmoothSectionNeighbourhood (pullback.snd p v) (cartesianMarks p v s hs j) := by
  let : IsOpenImmersion N.j := N.open_j
  let V := pullback (pullback.fst p v) N.j
  let i := pullback.fst (pullback.fst p v) N.j
  let g := pullback.snd p v
  have H : IsPullback (pullback.snd (pullback.fst p v) N.j) (i ≫ g) (N.j ≫ p) v :=
    (IsPullback.of_hasPullback (pullback.fst p v) N.j).flip.paste_vert
      (IsPullback.of_hasPullback p v)
  let l : T ⟶ V := pullback.lift (cartesianMarks p v s hs j) (v ≫ N.sectionLift) (by
    rw [cartesianMarks_fst, Category.assoc, N.factor])
  exact {
    U := V
    j := i
    open_j := inferInstance
    sectionLift := l
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) H N.smooth }

private theorem actualCartesianMark_range
    {S Y T : Scheme.{0}} {n : ℕ} (p : Y ⟶ S) (v : T ⟶ S)
    (s : Fin n → (S ⟶ Y)) (hs : ∀ j, s j ≫ p = 𝟙 S) (j : Fin n) :
    Set.range (cartesianMarks p v s hs j) = (pullback.fst p v) ⁻¹' Set.range (s j) := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    (Scheme.image_preimage_eq_of_isPullback (cartesianMarkedSection_isPullback p v s hs j).flip
      (Set.univ : Set S))

set_option maxHeartbeats 1600000 in
-- The comparison is on both successive Cartesian schemes and the literal section maps.
/-- The original model's fibre over a field whose base point belongs to
the original image is the actual stable marked family over that field. -/
def actualStableScalarModel_fieldFamily_at_image
    {S T Y : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S) (p : Y ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin n → (S ⟶ Y)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = q ≫ m i)
    (hD : Pairwise fun j k ↦ Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSmooth : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j)))
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n := by
  let f := pullback.snd p y
  let s := cartesianMarks p y m hm
  let hs := cartesianMarks_snd p y m hm
  have hy' (L : Type) [Field L] (u : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
      (u ≫ y) (IsLocalRing.closedPoint L) ∈ Set.range q := by
    rw [Scheme.Hom.comp_apply, show u (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint K
      from Subsingleton.elim _ _]
    exact hy
  have hf (L : Type) [Field L] (u : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
      ConnectedSpace ↥(pullback p (u ≫ y)) ∧ Nonempty (PrestableFieldFibre (pullback.snd p
        (u ≫ y)) g) :=
    actualStableScalarModel_prestableFieldFibre_at_image F q p hp E hE (u ≫ y) (hy' L u)
  let : GeometricallyReduced p := geometricallyReduced_of_actualNodalFieldFibres p hp
  let G : PointedPrestableFamily (Spec (CommRingCat.of K)) g n := {
    curve := pullback p y
    projection := f
    proper := inferInstance
    flat := inferInstance
    lfp := inferInstance
    connected := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ u =>
      (iteratedPullbackIso p y u).hom.homeomorph.connectedSpace_iff.mpr ((hf L u).1)⟩
    reduced := inferInstance
    geometricFibres := fun L _ u => prestableFieldFibre_of_iso ((hf L u).2.some)
      (iteratedPullbackIso p y u) (iteratedPullbackIso_snd _ _ _)
    marks := s
    section_eq := hs
    disjoint := by
      intro j k hjk
      rw [actualCartesianMark_range, actualCartesianMark_range]
      exact (hD hjk).preimage _
    smoothMarks := fun j => actualCartesianSmoothMarkNeighbourhood p y m hm j (hSmooth j).some }
  refine ⟨G, fun L _ _ u => ?_⟩
  let A := iteratedCartesianMarkedIso p y u m hm
  let : Finite (MarkedFamilyIso (pullback.snd p (u ≫ y)) (pullback.snd p (u ≫ y))
      (cartesianMarks p (u ≫ y) m hm) (cartesianMarks p (u ≫ y) m hm)) :=
    actualStableScalarModel_finiteMarkedAutomorphisms_at_image F q p E hE m hm hRead
      (u ≫ y) (hy' L u)
  exact Finite.of_injective A.automorphismEquiv A.automorphismEquiv.injective

end WP.AlgebraicGeometry.MarkedCurves
