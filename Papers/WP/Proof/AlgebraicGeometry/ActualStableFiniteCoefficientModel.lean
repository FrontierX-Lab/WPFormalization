import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableModelConstructibleStratum

/-! Stability refinement of finite coefficient models for every marking count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable {g n : ℕ}

/-- A Cartesian marked isomorphism gives the two original scalar comparison equations. -/
theorem actualScalarComparison_of_cartesianMarkedIso {S T : Scheme.{0}}
    (q : T ⟶ S) (F : StableMarkedCurveFamily T g n) (G : StableMarkedCurveFamily S g n)
    (a : F ⟶ cartesianStableFamily G q) :
    ∃ E : F.prestable.curve ≅ pullback q G.prestable.projection,
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = q ≫ G.prestable.marks j := by
  let p := G.prestable.projection
  let A : MarkedFamilyIso F.prestable.projection (pullback.snd p q) F.prestable.marks
      (cartesianMarks p q G.prestable.marks G.prestable.section_eq) := a
  refine ⟨A.iso ≪≫ pullbackSymmetry p q, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst, A.hom_over]
  · intro j
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
      ← Category.assoc, A.marks, cartesianMarks_fst]

variable (R : Type) [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hOpen : ActualGenericStableOpen g n)

include hOpen

set_option maxHeartbeats 2300000 in
-- Compare the two scalar changes on the exact same prestable family and ordered marks.
/-- Stability spreads to a single finite coefficient stage even in the absence
of markings. The pullback comparison is a morphism of stable marked families. -/
theorem exists_actualStableFiniteCoefficientModelIso :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g n),
      Nonempty (F ⟶ cartesianStableFamily G (baseMap ℂ R v)) := by
  obtain ⟨w, P, E, hE, hRead⟩ := exists_actualPrestableFiniteCoefficientModel R F
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let q := baseMap ℂ R w
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  obtain ⟨W, hW, hImage, hGood⟩ := exists_constructibleImageCover (algebraMap A R)
    (actualStableModelFieldLocus P) (fun x =>
      exists_actualStableModel_constructibleStratum (A := A) hOpen F q P E hE hRead _ ⟨x, rfl⟩)
  obtain ⟨v, h, hV⟩ := exists_actualFiniteCoefficientStage_constructibleCover ℂ R w W hW hImage
  let B := affineFiniteCoefficientAlgebra ℂ R v
  let φ : A →+* B := (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
  let u := Spec.map (CommRingCat.ofHom φ)
  let t := baseMap ℂ R v
  have hU : t ≫ u = q := (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE h).op)
  have hs : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily P u) := by
    intro K _ _ z
    apply (actualFibreFinite_cartesian_iff P u z).mpr
    have hx : (z ≫ u) (IsLocalRing.closedPoint K) ∈ actualStableModelFieldLocus P := by
      change PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint K)) ∈ actualStableModelFieldLocus P
      exact hGood _ (hV (z (IsLocalRing.closedPoint K)))
    exact hx K (z ≫ u) rfl
  let G : StableMarkedCurveFamily (stageSpec ℂ R v) g n := ⟨cartesianPrestableFamily P u, hs⟩
  have A' : Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd P.projection (t ≫ u))
      F.prestable.marks (cartesianMarks P.projection (t ≫ u) P.marks P.section_eq)) := by
    rw [hU]
    exact ⟨actualMarkedIso_from_scalarComparison q P.projection F.prestable.projection E hE
      F.prestable.marks F.prestable.section_eq P.marks P.section_eq hRead⟩
  obtain ⟨a⟩ := A'
  let b := iteratedCartesianMarkedIso P.projection u t P.marks P.section_eq
  exact ⟨v, G, ⟨a.trans b.symm⟩⟩

/-- The stable finite coefficient model has the requested scalar comparison
on its original universal curve, projection, and ordered markings. -/
theorem exists_actualStableFiniteCoefficientModel :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g n)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) G.prestable.projection),
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
        ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ =
          baseMap ℂ R v ≫ G.prestable.marks j := by
  obtain ⟨v, G, ⟨a⟩⟩ := exists_actualStableFiniteCoefficientModelIso R F hOpen
  exact ⟨v, G, actualScalarComparison_of_cartesianMarkedIso (baseMap ℂ R v) F G a⟩

end WP.AlgebraicGeometry.MarkedCurves
