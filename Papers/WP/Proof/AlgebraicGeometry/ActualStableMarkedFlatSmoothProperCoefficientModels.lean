import Papers.WP.Proof.AlgebraicGeometry.ActualStableFlatProperFiniteCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothMarkedProperFiniteCoefficientModel

/-! The same proper flat nodal coefficient model has disjoint marked
sections with actual relative smooth neighbourhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable {S T Y : Scheme.{0}} (v : T ⟶ S) (p : Y ⟶ S) (a : S ⟶ Y)
  (ha : a ≫ p = 𝟙 S)

private theorem scalarSection_range :
    Set.range (actualScalarSection v p a ha) =
      (pullback.snd v p) ⁻¹' Set.range a := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    (Scheme.image_preimage_eq_of_isPullback (actualScalarSection_isPullback v p a ha).flip
      (Set.univ : Set S))

/-- Pull back a chosen smooth neighbourhood of a section on the very same
original scheme. The factorization is the actual scalar extension of the section. -/
def actualScalarSection_smoothNeighbourhood
    (N : SmoothSectionNeighbourhood p a) :
    SmoothSectionNeighbourhood (pullback.fst v p) (actualScalarSection v p a ha) := by
  let _ : IsOpenImmersion N.j := N.open_j
  let V := pullback (pullback.snd v p) N.j
  let j := pullback.fst (pullback.snd v p) N.j
  let l : T ⟶ V := pullback.lift (actualScalarSection v p a ha) (v ≫ N.sectionLift) (by
    rw [actualScalarSection_snd, Category.assoc, N.factor])
  have H : IsPullback (pullback.snd (pullback.snd v p) N.j) (j ≫ pullback.fst v p)
      (N.j ≫ p) v :=
    (IsPullback.of_hasPullback (pullback.snd v p) N.j).flip.paste_vert
      (IsPullback.of_hasPullback v p).flip
  exact {
    U := V
    j := j
    open_j := inferInstance
    sectionLift := l
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) H N.smooth }

set_option maxHeartbeats 1600000 in
-- The proof retains the original ordered marked comparison while refining the proper model.
/-- The original stable marked curve is the exact scalar extension
of a proper flat finitely presented coefficient model with its ordered
sections disjoint and contained in their relative smooth loci. Every
field-valued fibre has its actual nodal charts and is reduced. -/
theorem exists_actualStableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      Flat pZ ∧ LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      HasActualNodalFieldFibres pZ ∧ GeometricallyReduced pZ ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      (Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l))) ∧
      (∀ j, Nonempty (SmoothSectionNeighbourhood pZ (τ j))) := by
  obtain ⟨w, Y, p, E, b, hFP, hProper, hE, hb, hRead, hD, hSmooth⟩ :=
    exists_actualStableMarkedCurveSmoothMarksProperFiniteCoefficientModel R F
  let _ : LocallyOfFinitePresentation p := hFP
  let _ : IsProper p := hProper
  obtain ⟨i, hFlat, hNodal⟩ :=
    exists_actualStableMarkedCurveProperModelFlatNodalRefinement ℂ R F p E hE
  let v := (toStage ℂ R w).app i
  let p' := pullback.fst v p
  let b' (j : Fin n) := actualScalarSection v p (b j) (hb j)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap ℂ R i.left.unop) v (baseMap ℂ R w) (stageCone_base ℂ R w i) p
    F.prestable.projection E hE F.prestable.marks F.prestable.section_eq b hb hRead
  refine ⟨i.left.unop, _, p', E', b', hFlat, inferInstance, inferInstance,
    hNodal, geometricallyReduced_of_actualNodalFieldFibres p' hNodal, hE',
    fun j ↦ actualScalarSection_fst v p (b j) (hb j), hRead', ?_, ?_⟩
  · intro j l hjl
    change Disjoint (Set.range (actualScalarSection v p (b j) (hb j)))
      (Set.range (actualScalarSection v p (b l) (hb l)))
    rw [scalarSection_range, scalarSection_range]
    exact Set.disjoint_left.mpr fun _ hj hl ↦ Set.disjoint_left.mp (hD hjl) hj hl
  · intro j
    obtain ⟨N⟩ := hSmooth j
    exact ⟨actualScalarSection_smoothNeighbourhood v p (b j) (hb j) N⟩

/-- The original stable marked curve is the exact scalar extension
of a proper flat finitely presented coefficient model with its ordered
sections disjoint and contained in their relative smooth loci. -/
theorem exists_actualStableMarkedCurveFlatSmoothMarksProperFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      Flat pZ ∧ LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      (Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l))) ∧
      (∀ j, Nonempty (SmoothSectionNeighbourhood pZ (τ j))) := by
  obtain ⟨w, Z, p, E, τ, hFlat, hFP, hProper, _, _, hE, hb, hRead, hD, hSmooth⟩ :=
    exists_actualStableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel R F
  exact ⟨w, Z, p, E, τ, hFlat, hFP, hProper, hE, hb, hRead, hD, hSmooth⟩

end WP.AlgebraicGeometry.MarkedCurves
