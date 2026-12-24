import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFibreStructureCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedCechCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFlatCochainDetection

/-! The actual augmented structure Čech complex of the original trinion is
exact over a Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TensorProduct
open WP.Geometry WP.Geometry.ComponentStability WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev O (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

section Field

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev G := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
private abbrev X := (G F K y).prestable.curve
private abbrev q := (G F K y).prestable.projection

/-- On every actual original field fibre the entire augmented structure
complex, including its genuine affine constants, is exact. -/
theorem actualTrinionFibre_structure_augmentedExact {m : ℕ}
    (U : Fin m → (X F K y).Opens) (hU : iSup U = ⊤) :
    let C := actualStructureAugmentedOrderedCech (q F K y) U
    Function.Injective (C.d 0 1).hom ∧
      ∀ j, Function.Exact (C.d j (j + 1)).hom (C.d (j + 1) (j + 2)).hom := by
  dsimp only
  constructor
  · rw [actualStructureAugmentedOrderedCech_d_zero]
    intro a b hab
    apply (actualTrinionFibre_structureConstants_bijective F K y).injective
    let A := (affineGroundModuleSheafFunctor (q F K y)).obj (O (X F K y))
    exact (actualFiniteOrderedCech_topCochain_injective A U hU) hab
  · intro j
    cases j with
    | zero =>
      rw [actualStructureAugmentedOrderedCech_d_zero, actualStructureAugmentedOrderedCech_d_succ]
      exact actualTrinionFibre_structure_orderedCech_degreeZero F K y U hU
    | succ n =>
      rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ]
      exact actualTrinionFibre_structure_orderedCech_positiveExact F K y U n

end Field

section Cartesian

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  {X Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) (q : X ⟶ Spec (CommRingCat.of R))
  (g : Y ⟶ X) (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  [X.IsSeparated] {m : ℕ} (U : Fin m → X.Opens) (hU : ∀ i, IsAffineOpen (U i))

private abbrev source := actualStructureAugmentedOrderedCech q U
private abbrev target := actualStructureAugmentedOrderedCech p (g ⁻¹ᵁ U ·)

omit [X.IsSeparated] in
private theorem tensor_d_apply (n : ℕ) (z : K ⊗[R] (source q U).X n) :
    (((source q U).d n (n + 1)).hom.lTensor K) z =
      AlgebraTensorModule.lTensor K K ((source q U).d n (n + 1)).hom z := by
  induction z using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include H hU in
/-- The exactness test on the actual affine coefficient extension follows
from the original augmented complex on the Cartesian pullback. -/
theorem actualStructureAugmentedCech_scalarExact_of_cartesian
    (hi : Function.Injective ((target p g U).d 0 1).hom)
    (he : ∀ j, Function.Exact ((target p g U).d j (j + 1)).hom
      ((target p g U).d (j + 1) (j + 2)).hom) :
    actualCochainScalarExact (source q U) K := by
  let E (n : ℕ) : K ⊗[R] (source q U).X n ≃ₗ[K] (target p g U).X n :=
    actualStructureAugmentedCechCartesianEquiv q U hU H n
  have hw (n : ℕ) (z : K ⊗[R] (source q U).X n) :
      E (n + 1) (((source q U).d n (n + 1)).hom.lTensor K z) =
        (target p g U).d n (n + 1) (E n z) := by
    rw [tensor_d_apply]
    exact actualStructureAugmentedCechCartesianEquiv_d q U hU H n z
  constructor
  · intro x y hxy
    apply (E 0).injective
    apply hi
    simpa only [← hw] using congrArg (E 1) hxy
  · intro n z
    constructor
    · intro hz
      have hz' : (target p g U).d (n + 1) (n + 2) (E (n + 1) z) = 0 := by
        rw [← hw, hz, map_zero]
      obtain ⟨w, h⟩ := (he n _).mp hz'
      refine ⟨(E n).symm w, (E (n + 1)).injective ?_⟩
      rw [hw, LinearEquiv.apply_symm_apply]
      exact h
    · rintro ⟨w, rfl⟩
      apply (E (n + 2)).injective
      rw [hw, hw, map_zero]
      exact (he n _).mpr ⟨E n w, rfl⟩

end Cartesian

section Noetherian

variable {R : Type} [CommRing R] [IsNoetherianRing R]
  (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
  {m : ℕ}

private abbrev B := actualGenusZeroTrinionStableMarkedFamily F
private abbrev X₀ := (B F).prestable.curve
private abbrev q₀ := (B F).prestable.projection

/-- Original affine structure Čech exactness over an arbitrary Noetherian
base, using every actual residue field of that same base. -/
theorem actualTrinion_structure_augmentedExact_of_noetherian
    (U : Fin m → (X₀ F).Opens) (hCover : iSup U = ⊤) (hU : ∀ i, IsAffineOpen (U i)) :
    let C := actualStructureAugmentedOrderedCech (q₀ F) U
    Function.Injective (C.d 0 1).hom ∧
      ∀ j, Function.Exact (C.d j (j + 1)).hom (C.d (j + 1) (j + 2)).hom := by
  let p := q₀ F
  let : IsProper p := (B F).prestable.proper
  let : Flat p := (B F).prestable.flat
  let : (X₀ F).IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  apply actualFlatCochainExact_of_primeFibres (actualStructureAugmentedOrderedCech p U)
    (actualStructureAugmentedOrderedCech_flat p U hU)
  intro I hI
  let K := I.ResidueField
  let y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let g := pullback.fst p y
  let p' := pullback.snd p y
  have hV : (⨆ i, g ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hCover, Scheme.Hom.preimage_top]
  have hE := actualTrinionFibre_structure_augmentedExact F K y (g ⁻¹ᵁ U ·) hV
  exact actualStructureAugmentedCech_scalarExact_of_cartesian p' p g
    (IsPullback.of_hasPullback p y) U hU hE.1 hE.2

/-- The unaugmented structure complex of the same Noetherian trinion
has no positive ordered Čech cohomology on an actual affine cover. -/
theorem actualTrinion_structureCech_positiveExact_of_noetherian
    (U : Fin m → (X₀ F).Opens) (hCover : iSup U = ⊤) (hU : ∀ i, IsAffineOpen (U i)) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (q₀ F)).obj (O (X₀ F))) U) := by
  intro n
  have h := (actualTrinion_structure_augmentedExact_of_noetherian F U hCover hU).2 (n + 1)
  rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ] at h
  exact h

end Noetherian

end WP.AlgebraicGeometry.MarkedCurves
