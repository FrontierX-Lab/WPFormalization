import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelConstructibleStratum
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelScalarRefinement

/-! A single finite coefficient stage carries a prestable family of
the original genus, with the actual ordered markings, over every point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

set_option maxHeartbeats 2350000 in
-- The comparison keeps the original curve and marks through both actual coefficient changes.
/-- Every original stable family with at least one marking over an arbitrary
complex algebra has an actual pointed prestable model over a finitely
generated complex subalgebra. The projection and ordered sections pull
back to the original ones. -/
theorem exists_actualPointedPrestableFiniteCoefficientModel (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)) :
    ∃ (v : Finset R) (G : PointedPrestableFamily (stageSpec ℂ R v) g (n + 1))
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
      exists_actualPrestableModel_constructibleStratum (A := A) b F q p hNodal E hE
        (m 0) (hm 0) _ ⟨x, rfl⟩)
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
  let G := actualPointedPrestableFamily_of_scalarFieldFibres u p hNodal m hm hD hSm hF
  exact ⟨v, G, E', hE', hRead'⟩

end WP.AlgebraicGeometry.MarkedCurves
