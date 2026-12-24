import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueOrderedCechPositiveExact

/-! Degree-zero and positive ordered Čech exactness for the actual
structure sheaf on every original trinion field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev G := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
private abbrev X := (G F K y).prestable.curve
private abbrev q := (G F K y).prestable.projection
private abbrev L := SheafOfModules.unit (X F K y).ringCatSheaf
private abbrev M := (affineGroundModuleSheafFunctor (q F K y)).obj (L F K y)

/-- The structure sheaf of the actual original trinion fibre has exactly the original constants. -/
theorem actualTrinionFibre_structureConstants_bijective :
    Function.Bijective (GroundSections.constants (q F K y)) := by
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  exact GroundSections.constants_bijective_of_iso a.iso (q F K y) (lineStructureMorphism K)
    a.hom_over (ProjectiveLineSections.constants_bijective K)

/-- The actual additive structure sheaf on the original fibre has zero native first cohomology. -/
theorem actualTrinionFibre_structure_nativeH1_zero :
    letI := structureHasExt (X F K y)
    Subsingleton ((structureAb (X F K y)).H 1) := by
  let := structureHasExt (X F K y)
  let A := structureAb (X F K y)
  let i : A ⟶ Injective.under A := Injective.ι A
  let D := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hD : D.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  exact subsingleton_H1_of_global_surjective D hD
    (global_surjective_of_structure_iso a.iso.symm (line_global_surjective K)
      i (cokernel.π i) (cokernel.condition i) hD)

/-- Positive ordered Čech cohomology of the original fibre structure sheaf vanishes. -/
theorem actualTrinionFibre_structure_orderedCech_positiveExact {m : ℕ}
    (U : Fin m → (X F K y).Opens) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (M F K y) U) := by
  refine actualFiniteOrderedCechComplex_exact_of_exactOneOnIntersections (M F K y)
    (fun _ => True) (fun _ _ _ _ => trivial) ?_ m U (fun _ => trivial)
  intro l T _
  by_cases hT : iSup T = ⊤
  · let := structureHasExt (X F K y)
    exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero (M F K y) T hT
      (actualTrinionFibre_structure_nativeH1_zero F K y)
  · let A := (X F K y).ringCatSheaf
    let e := coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit A)
    let : (L F K y).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent A).prop_of_iso e
        (inferInstance : (SheafOfModules.free (R := A) PUnit).IsQuasicoherent)
    exact actualFiniteOrderedCech_exact_one_of_affine_union (q F K y)
      (L F K y) T (actualGenusZeroTrinionFibre_properOpen_isAffineOpen F K y (iSup T) hT)

/-- The original augmentation by scalars accounts for all actual degree-zero cycles. -/
theorem actualTrinionFibre_structure_orderedCech_degreeZero {m : ℕ}
    (U : Fin m → (X F K y).Opens) (hU : iSup U = ⊤) :
    let C := actualFiniteOrderedCechComplex (M F K y) U
    Function.Exact
      (fun k : K => actualFiniteOrderedCech_topCochain (M F K y) U
        (GroundSections.constants (q F K y) k))
      (fun x : C.X 0 => C.d 0 1 x) := by
  dsimp only
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := exists_topSection_of_actualOrderedCechCycle (M F K y) U hU z hz
    obtain ⟨k, hk⟩ := (actualTrinionFibre_structureConstants_bijective F K y).2 a
    exact ⟨k, funext fun s =>
      (congrArg (fun a => actualFiniteOrderedCech_topCochain (M F K y) U a s) hk).trans (ha s)⟩
  · rintro ⟨k, rfl⟩
    exact actualFiniteOrderedCech_topCochain_cycle (M F K y) U
      (GroundSections.constants (q F K y) k)

end WP.AlgebraicGeometry.MarkedCurves
