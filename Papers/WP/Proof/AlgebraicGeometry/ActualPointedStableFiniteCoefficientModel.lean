import Papers.WP.Proof.AlgebraicGeometry.ActualStableModelConstructibleStratum

/-! Finite coefficient models of the original stable marked family, with both
the Cartesian isomorphism and the original ordered-section equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private theorem refineComparison {X S T : Scheme.{0}} {g m : ℕ}
    (F : StableMarkedCurveFamily X g m) (G : PointedPrestableFamily S g m)
    (q : X ⟶ S) (v : X ⟶ T) (u : T ⟶ S) (h : v ≫ u = q)
    (E : F.prestable.curve ≅ pullback q G.projection)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = q ≫ G.marks j) :
    Nonempty (MarkedFamilyIso F.prestable.projection
      (cartesianPrestableFamily (cartesianPrestableFamily G u) v).projection F.prestable.marks
      (cartesianPrestableFamily (cartesianPrestableFamily G u) v).marks) := by
  subst q
  let A := actualMarkedIso_from_scalarComparison (v ≫ u) G.projection F.prestable.projection E hE
    F.prestable.marks F.prestable.section_eq G.marks G.section_eq hRead
  exact ⟨A.trans (iteratedCartesianMarkedIso G.projection u v G.marks G.section_eq).symm⟩

set_option maxHeartbeats 2200000 in
-- Spread the geometric stability tests on the original coefficient stage, then refine once.
/-- The finite coefficient stage retains the stable marked family itself after pullback. -/
theorem exists_actualPointedStableFiniteCoefficientModelIso
    (R : Type) [CommRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hOpen : ActualGenericStableOpen g (n + 1)) :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g (n + 1)),
      Nonempty (F ⟶ cartesianStableFamily G (baseMap ℂ R v)) := by
  obtain ⟨w, P, E, hE, hRead⟩ := exists_actualPointedPrestableFiniteCoefficientModel R F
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
  have hU : baseMap ℂ R v ≫ u = q := (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE h).op)
  have hs : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily P u) := by
    intro K _ _ z
    apply (actualFibreFinite_cartesian_iff P u z).mpr
    have hx : (z ≫ u) (IsLocalRing.closedPoint K) ∈ actualStableModelFieldLocus P := by
      change PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint K)) ∈ actualStableModelFieldLocus P
      exact hGood _ (hV (z (IsLocalRing.closedPoint K)))
    exact hx K (z ≫ u) rfl
  let G : StableMarkedCurveFamily (stageSpec ℂ R v) g (n + 1) :=
    ⟨cartesianPrestableFamily P u, hs⟩
  exact ⟨v, G, refineComparison F P q (baseMap ℂ R v) u hU E hE hRead⟩

/-- The structural comparison with a stable finite coefficient stage
preserves the actual projection and all the original marked sections. -/
theorem exists_actualPointedStableFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hOpen : ActualGenericStableOpen g (n + 1)) :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g (n + 1))
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) G.prestable.projection),
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
        ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ =
          baseMap ℂ R v ≫ G.prestable.marks j := by
  obtain ⟨v, G, ⟨a⟩⟩ := exists_actualPointedStableFiniteCoefficientModelIso R F hOpen
  let q := baseMap ℂ R v
  let p := G.prestable.projection
  let A : MarkedFamilyIso F.prestable.projection (pullback.snd p q) F.prestable.marks
      (cartesianMarks p q G.prestable.marks G.prestable.section_eq) := a
  refine ⟨v, G, A.iso ≪≫ pullbackSymmetry p q, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst, A.hom_over]
  · intro j
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
      ← Category.assoc, A.marks, cartesianMarks_fst]

end WP.AlgebraicGeometry.MarkedCurves
