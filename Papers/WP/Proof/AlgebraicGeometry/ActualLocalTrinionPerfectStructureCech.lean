import Papers.WP.Proof.AlgebraicGeometry.ActualLocalTrinionFiniteStructureCech
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechFiniteProjectiveModel

/-! The original trinion over an arbitrary local base from a perfect model of
its literal finite affine structural Čech complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry

/-- A finite-projective model of the actual nonnegatively graded finite ordered
complex. The model comes with its genuine morphism of cochain complexes. -/
structure ActualOrderedCechFiniteProjectiveModel {R : Type} [CommRing R]
    (C : CochainComplex (ModuleCat.{0} R) ℕ) where
  complex : CochainComplex (ModuleCat.{0} R) ℤ
  comparison : complex ⟶ C.extend ComplexShape.embeddingUpNat
  quasiIso : QuasiIso comparison
  bound : ℕ
  bounded : ∀ n : ℤ, (bound : ℤ) ≤ n → Subsingleton (complex.X n)
  finite : ∀ n, Module.Finite R (complex.X n)
  projective : ∀ n, Module.Projective R (complex.X n)

namespace MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
  (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)

private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks
private abbrev O :=
  (affineGroundModuleSheafFunctor (q F)).obj (SheafOfModules.unit (X F).ringCatSheaf)

set_option maxHeartbeats 950000 in
-- This comparison uses both the original structural restrictions and the actual closed fibre.
/-- The actual structure Čech complex of the local trinion is positively
exact if it has a finite-projective model over the original local ring. -/
theorem actualLocalTrinion_structureCech_positiveExact_of_finiteProjectiveModel
    {m : ℕ} (U : Fin m → (X F).Opens) (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (P : ActualOrderedCechFiniteProjectiveModel (actualFiniteOrderedCechComplex (O F) U)) :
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
  let C := actualFiniteOrderedCechComplex (O F) U
  let : QuasiIso P.comparison := P.quasiIso
  apply actualOrderedCech_positiveExact_of_finiteProjectiveModel C P.comparison (max P.bound m)
    (fun n hn => P.bounded n (by omega))
    (fun n hn => actualFiniteOrderedCechComplex_bounded (O F) U n (by omega))
    P.finite P.projective
  · intro n
    have hFlat := actualStructureAugmentedOrderedCech_flat (q F) U hAff (n + 1)
    exact hFlat
  · intro n
    have h := hScalar.2 (n + 1)
    change Function.Exact
      (((actualStructureAugmentedOrderedCech (q F) U).d (n + 1) (n + 2)).hom.lTensor k)
      (((actualStructureAugmentedOrderedCech (q F) U).d (n + 2) (n + 3)).hom.lTensor k) at h
    rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ] at h
    exact h

/-- An original stable trinion over a complex local base with the indicated
perfect structural Čech models is the original three-marked relative line. -/
theorem exists_actualStableTrinionLocal_markedRelativeLineIso_of_finiteProjectiveModel
    (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
    (hModel : ∀ (m : ℕ) (U : Fin m → G.prestable.curve.Opens), iSup U = ⊤ →
      (∀ i, IsAffineOpen (U i)) →
      Nonempty (ActualOrderedCechFiniteProjectiveModel (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor G.prestable.projection).obj
          (SheafOfModules.unit G.prestable.curve.ringCatSheaf)) U))) :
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
  have hExact (m : ℕ) (U : Fin m → (X F).Opens)
      (hCover : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i)) :
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (O F) U) := by
    obtain ⟨P⟩ := hModel m U hCover hAff
    exact actualLocalTrinion_structureCech_positiveExact_of_finiteProjectiveModel F U hCover hAff P
  have h := exists_actualTrinion_markedRelativeLineIso_of_residueSections F ℂ ρ
    (actualTrinionPositiveDivisorSection_surjective_of_structurePositiveExact F hExact)
  change Nonempty (MarkedFamilyIso G.prestable.projection
    (pullback.snd (WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism ℂ) (basePoint ℂ R ρ))
    G.prestable.marks (originalRelativeMark ℂ (basePoint ℂ R ρ))) at h
  rw [hy] at h
  exact h

end MarkedCurves

end WP.AlgebraicGeometry
