import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionStructureNoetherianCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionCartierLineCechLift
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalTrinionMarkedIsoOfSections
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange

/-! The actual local trinion can use finite structure cohomology and just
its classified closed fibre to recover the original marked relative line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
  (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)

private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks
private abbrev O :=
  (affineGroundModuleSheafFunctor (q F)).obj (SheafOfModules.unit (X F).ringCatSheaf)
private abbrev C {m : ℕ} (U : Fin m → (X F).Opens) := actualStructureAugmentedOrderedCech (q F) U
private abbrev PosH {m : ℕ} (U : Fin m → (X F).Opens) (n : ℕ) :=
  (LinearMap.ker (((C F U).d (n + 1) (n + 2)).hom)) ⧸
    LinearMap.range (actualCechDifferentialToCycles (C F U) n)

set_option maxHeartbeats 950000 in
-- Use the same coefficient tensor comparison as on the original closed residue fibre.
/-- The original structure Čech complex over the local base has positive
exactness when its original cohomology is finite. The residue test uses
only the actual classified closed fibre. -/
theorem actualLocalTrinion_structureCech_positiveExact_of_finite
    {m : ℕ} (U : Fin m → (X F).Opens) (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hFinite : ∀ n, Module.Finite R (PosH F U n)) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (O F) U) := by
  let : IsProper (q F) := (A F).prestable.proper
  let : Flat (q F) := (A F).prestable.flat
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let k := IsLocalRing.ResidueField R
  let y := Spec.map (CommRingCat.ofHom (algebraMap R k))
  let f := pullback.fst (q F) y
  let p := pullback.snd (q F) y
  have hV : (⨆ i, f ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hCover, Scheme.Hom.preimage_top]
  have hResidue := actualTrinionFibre_structure_augmentedExact F k y (f ⁻¹ᵁ U ·) hV
  have hScalar := actualStructureAugmentedCech_scalarExact_of_cartesian p (q F) f
    (IsPullback.of_hasPullback (q F) y) U hAff hResidue.1 hResidue.2
  have hBound (n : ℕ) (hn : m + 1 ≤ n) : Subsingleton ((C F U).X n) := by
    cases n with
    | zero => omega
    | succ n =>
      exact actualFiniteOrderedCechComplex_bounded (O F) U n (Nat.le_of_succ_le_succ hn)
  have h := actualBoundedCech_positiveExact_of_finite_residue (C F U) (m + 1) hBound
    (actualStructureAugmentedOrderedCech_flat (q F) U hAff) hFinite hScalar.2
  intro n
  specialize h (n + 1)
  change Function.Exact
    ((actualStructureAugmentedOrderedCech (q F) U).d (n + 1) (n + 2)).hom
    ((actualStructureAugmentedOrderedCech (q F) U).d (n + 2) (n + 3)).hom at h
  rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ] at h
  exact h

/-- The original stable trinion over a local ring with finite actual
structure cohomology is the original three-marked relative line. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_finite_structureCech
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (hFinite : ∀ (m : ℕ) (U : Fin m → (X F).Opens), iSup U = ⊤ →
      (∀ i, IsAffineOpen (U i)) → ∀ n, Module.Finite R (PosH F U n)) :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) :=
  exists_actualTrinion_markedRelativeLineIso_of_residueSections F K ρ
    (actualTrinionPositiveDivisorSection_surjective_of_structurePositiveExact F
      (fun m U hCover hAff => actualLocalTrinion_structureCech_positiveExact_of_finite
        F U hCover hAff (hFinite m U hCover hAff)))

/-- Apply the finite structure cohomology criterion to an original stable
trinion over a complex local base. The geometric component data are
produced from that original family. -/
theorem exists_actualStableTrinionLocal_markedRelativeLineIso_of_finite_structureCech
    (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
    (hFinite : ∀ (m : ℕ) (U : Fin m → G.prestable.curve.Opens), iSup U = ⊤ →
      (∀ i, IsAffineOpen (U i)) → ∀ n,
        let C := actualStructureAugmentedOrderedCech G.prestable.projection U
        Module.Finite R ((LinearMap.ker (C.d (n + 1) (n + 2)).hom) ⧸
          LinearMap.range (actualCechDifferentialToCycles C n))) :
    Nonempty (MarkedFamilyIso G.prestable.projection
      (pullback.snd (WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ) y)
      G.prestable.marks (originalRelativeMark ℂ y)) := by
  let F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3 :=
    ⟨G.prestable, actualStableTrinion_geometricComponentStable y G⟩
  let ρ := (Spec.preimage y).hom.comp (Polynomial.evalRingHom (0 : ℂ))
  have hy : basePoint ℂ R ρ = y := by
    rw [basePoint, ← Spec.map_preimage y]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Spec.preimage y).hom ((Polynomial.C r).eval 0) = (Spec.preimage y).hom r
    rw [Polynomial.eval_C]
  have h := exists_actualTrinion_markedRelativeLineIso_of_finite_structureCech F ℂ ρ hFinite
  change Nonempty (MarkedFamilyIso G.prestable.projection
    (pullback.snd (WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ) (basePoint ℂ R ρ))
    G.prestable.marks (originalRelativeMark ℂ (basePoint ℂ R ρ))) at h
  rw [hy] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves
