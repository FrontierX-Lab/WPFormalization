import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAuxiliaryScalarMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAuxiliaryScalarNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAuxiliaryFibres

/-! An arbitrary pointed prestable curve spreads out before imposing stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open Opposite Topology ActualFiniteCoefficientStage

variable {S T Y : Scheme.{0}} (v : T ⟶ S) (p : Y ⟶ S) (a : S ⟶ Y)
  (ha : a ≫ p = 𝟙 S)

private theorem scalarSection_range :
    Set.range (actualScalarSection v p a ha) =
      (pullback.snd v p) ⁻¹' Set.range a := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    (Scheme.image_preimage_eq_of_isPullback (actualScalarSection_isPullback v p a ha).flip
      (Set.univ : Set S))

set_option maxHeartbeats 1600000 in
-- The proof retains the original ordered marked comparison while refining the proper model.
theorem exists_actualPrestableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec ℂ R w)
      (E : F.curve ≅ pullback (baseMap ℂ R w) pZ)
      (τ : Fin n → (stageSpec ℂ R w ⟶ Z)),
      Flat pZ ∧ LocallyOfFinitePresentation pZ ∧ IsProper pZ ∧
      HasActualNodalFieldFibres pZ ∧ GeometricallyReduced pZ ∧
      E.hom ≫ pullback.fst _ _ = F.projection ∧
      (∀ j, τ j ≫ pZ = 𝟙 _) ∧
      (∀ j, F.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ τ j) ∧
      (Pairwise fun j l ↦ Disjoint (Set.range (τ j)) (Set.range (τ l))) ∧
      (∀ j, Nonempty (SmoothSectionNeighbourhood pZ (τ j))) := by
  obtain ⟨w, Y, p, E, b, hFP, hProper, hE, hb, hRead, hD, hSmooth⟩ :=
    exists_actualPrestableMarkedCurveSmoothMarksProperFiniteCoefficientModel R F
  let _ : LocallyOfFinitePresentation p := hFP
  let _ : IsProper p := hProper
  obtain ⟨i, hFlat, hNodal⟩ :=
    exists_actualPrestableMarkedCurveProperModelFlatNodalRefinement ℂ R F p E hE
  let v := (toStage ℂ R w).app i
  let p' := pullback.fst v p
  let b' (j : Fin n) := actualScalarSection v p (b j) (hb j)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap ℂ R i.left.unop) v (baseMap ℂ R w) (stageCone_base ℂ R w i) p
    F.projection E hE F.marks F.section_eq b hb hRead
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

set_option maxHeartbeats 2350000 in
-- The comparison keeps the original curve and marks through both actual coefficient changes.
theorem exists_prestable_model (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g (n + 1)) :
    ∃ (v : Finset R) (G : PointedPrestableFamily (stageSpec ℂ R v) g (n + 1))
      (E : F.curve ≅ pullback (baseMap ℂ R v) G.projection),
      E.hom ≫ pullback.fst _ _ = F.projection ∧
        ∀ j, F.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R v ≫ G.marks j := by
  obtain ⟨w, Y, p, E, m, hFlat, hFP, hProper, hNodal, _, hE, hm, hRead, hD, hSm⟩ :=
    exists_actualPrestableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel R F
  let : Flat p := hFlat
  let : LocallyOfFinitePresentation p := hFP
  let : IsProper p := hProper
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let q := baseMap ℂ R w
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  let b := Spec.algebraMap ℂ A
  obtain ⟨W, hW, hImage, hGood⟩ := exists_constructibleImageCover (algebraMap A R)
    (actualPrestableModelFieldLocus p g) (fun x =>
      exists_prestable_stratum (A := A) b F q p hNodal E hE
        (m 0) (hm 0) _ ⟨x, rfl⟩)
  obtain ⟨v, h, hV⟩ := exists_actualFiniteCoefficientStage_constructibleCover ℂ R w W hW hImage
  let B := affineFiniteCoefficientAlgebra ℂ R v
  let φ : A →+* B := (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
  let u := Spec.map (CommRingCat.ofHom φ)
  have hU : baseMap ℂ R v ≫ u = q := (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE h).op)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement (baseMap ℂ R v) u q hU p
    F.projection E hE F.marks F.section_eq m hm hRead
  have hF (K : Type) [Field K] (z : Spec (CommRingCat.of K) ⟶ stageSpec ℂ R v) :
      Nonempty (PrestableFieldFibre (pullback.snd p (z ≫ u)) g) := by
    have hx : (z ≫ u) (IsLocalRing.closedPoint K) ∈ actualPrestableModelFieldLocus p g := by
      change PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint K)) ∈
        actualPrestableModelFieldLocus p g
      exact hGood _ (hV (z (IsLocalRing.closedPoint K)))
    exact hx K (z ≫ u) rfl
  let G := actualPointedPrestableFamily_of_scalarFieldFibres u p hNodal m hm hD hSm hF
  exact ⟨v, G, E', hE', hRead'⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
