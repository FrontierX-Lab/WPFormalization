import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualStablePositiveWPMeasure
import Papers.WP.Proof.External.WeilPeterssonGeometry

/-! Choose the actual fixed-boundary WP moduli and measures on every
stable slice, using one original labelled reference per stable type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open WP WP.External
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource

namespace WP.V5.GenuineChildCut

/-- The chosen original complete reference is independent of the
nonnegative boundary lengths of the actual slice. -/
def actualWPReference (g n : ℕ) (st : Stable g n) : CofiniteSurfaceGroup :=
  (exists_actual_stable_WP_measure_of_positive_labels g n st).choose

/-- The actual ordered peripheral system of the same original reference. -/
def actualWPPeripheral (g n : ℕ) (st : Stable g n) :
    PeripheralSystem (actualWPReference g n st).val n :=
  (exists_actual_stable_WP_measure_of_positive_labels g n st).choose_spec.choose

/-- The physical reference pants of the same original marked quotient. -/
def actualWPPants (g n : ℕ) (st : Stable g n) :
    ReferencePants (actualWPReference g n st) (actualWPPeripheral g n st) g :=
  (exists_actual_stable_WP_measure_of_positive_labels g n st).choose_spec.choose_spec.choose

/-- The chosen original ordered reference labels all use positive primitive
peripheral words on the same original cusp classes. -/
theorem actualWPPeripheral_positive (g n : ℕ) (st : Stable g n) :
    ∀ j, PositiveParabolicPSL ((actualWPPeripheral g n st).generator j : PSL2) :=
  (exists_actual_stable_WP_measure_of_positive_labels g n st).choose_spec.choose_spec.choose_spec.1

private theorem actualWPFixedLaw (g n : ℕ) (st : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n st) L)
      (μ : Measure (BorderedWP.Moduli (actualWPPeripheral g n st) L)),
      Nonempty (BorderedWP.OrbifoldMeasureCharts (actualWPPeripheral g n st) F
        (actualGeometricMarkingGroup (actualWPPeripheral g n st))
        (BorderedWP.actualBorderedInversePrecompositionAction (actualWPPeripheral g n st) L
          (actualGeometricMarkingGroup (actualWPPeripheral g n st))) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
  (exists_actual_stable_WP_measure_of_positive_labels g n st).choose_spec.choose_spec.choose_spec.2
    L hL

/-- The actual fixed-coordinate chart from the chosen stable reference. -/
def actualWPStableFN (g n : ℕ) (st : Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    BorderedWP.ClassicalFNCoordinates (actualWPPants g n st) L :=
  (actualWPFixedLaw g n st L hL).choose

/-- The concrete fixed-slice orbifold measure from the actual marked quotient. -/
def actualWPStableMeasure (g n : ℕ) (st : Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Measure (BorderedWP.Moduli (actualWPPeripheral g n st) L) :=
  (actualWPFixedLaw g n st L hL).choose_spec.choose

/-- The stable slice uses the full original finite-stabilizer volume
formula with respect to its actual geometric marking action. -/
theorem actualWPStableMeasure_orbifold (g n : ℕ) (st : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let M := actualGeometricMarkingGroup (actualWPPeripheral g n st)
    Nonempty (BorderedWP.OrbifoldMeasureCharts (actualWPPeripheral g n st)
      (actualWPStableFN g n st L hL) M
      (BorderedWP.actualBorderedInversePrecompositionAction (actualWPPeripheral g n st) L M)
      (actualWPStableMeasure g n st L hL)) :=
  (actualWPFixedLaw g n st L hL).choose_spec.choose_spec.1

private structure ActualWPModuliSlice where
  carrier : Type
  measurable : MeasurableSpace carrier
  measure : @Measure carrier measurable
  finite : measure univ ≠ ⊤

private def actualWPAdmissibleSlice (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) : ActualWPModuliSlice :=
  ⟨BorderedWP.Moduli (actualWPPeripheral g n st) L, inferInstance,
    actualWPStableMeasure g n st L hL, (actualWPFixedLaw g n st L hL).choose_spec.choose_spec.2.2.1⟩

private def actualWPModuliSlice (g n : ℕ) (L : Fin n → ℝ) : ActualWPModuliSlice := by
  classical
  exact if h : Stable g n ∧ ∀ i, 0 ≤ L i then
    actualWPAdmissibleSlice g n L h.1 h.2
  else
    let _ : MeasurableSpace PEmpty := ⊥
    ⟨PEmpty, inferInstance, 0, by simp⟩

private theorem actualWPModuliSlice_stable (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    actualWPModuliSlice g n L = actualWPAdmissibleSlice g n L st hL := by
  classical
  exact dite_eq_left ⟨st, hL⟩

/-- The original actual moduli types on all stable nonnegative slices,
extended by the empty moduli type outside the admissible range. -/
def actualWPModuli (g n : ℕ) (L : Fin n → ℝ) : Type := (actualWPModuliSlice g n L).carrier

/-- On admissible slices the actual total family uses the original
labelled physical moduli quotient. -/
theorem actualWPModuli_stable (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    actualWPModuli g n L = BorderedWP.Moduli (actualWPPeripheral g n st) L :=
  congrArg ActualWPModuliSlice.carrier (actualWPModuliSlice_stable g n L st hL)

/-- There are no points in the total family on an unstable type. -/
theorem actualWPModuli_isEmpty_of_not_stable (g n : ℕ) (L : Fin n → ℝ)
    (hst : ¬ Stable g n) : IsEmpty (actualWPModuli g n L) := by
  classical
  have h : ¬ (Stable g n ∧ ∀ i, 0 ≤ L i) := fun p => hst p.1
  simp only [actualWPModuli, actualWPModuliSlice, dite_eq_right h]
  infer_instance

instance actualWPModuliMeasurable (g n : ℕ) (L : Fin n → ℝ) :
    MeasurableSpace (actualWPModuli g n L) := (actualWPModuliSlice g n L).measurable

/-- The actual original fixed-boundary WP orbifold measure on each
admissible slice of the total family. -/
def actualWPModuliMeasure (g n : ℕ) (L : Fin n → ℝ) : Measure (actualWPModuli g n L) :=
  (actualWPModuliSlice g n L).measure

/-- The measure in the total family is exactly the selected physical
orbifold measure on the same original stable quotient. -/
theorem actualWPModuliMeasure_stable (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    HEq (actualWPModuliMeasure g n L) (actualWPStableMeasure g n st L hL) := by
  have congrMeasure {A B : ActualWPModuliSlice} (e : A = B) : HEq A.measure B.measure := by
    cases e
    rfl
  exact congrMeasure (actualWPModuliSlice_stable g n L st hL)

private def ActualWPModuliSlice.measurableEquiv {A B : ActualWPModuliSlice} (e : A = B) :
    @MeasurableEquiv A.carrier B.carrier A.measurable B.measurable := by
  cases e
  exact @MeasurableEquiv.refl A.carrier A.measurable

private theorem ActualWPModuliSlice.map_measurableEquiv {A B : ActualWPModuliSlice} (e : A = B) :
    @Measure.map A.carrier B.carrier A.measurable B.measurable
      (ActualWPModuliSlice.measurableEquiv e) A.measure = B.measure := by
  cases e
  change @Measure.map A.carrier A.carrier A.measurable A.measurable id A.measure = A.measure
  exact @Measure.map_id A.carrier A.measurable A.measure

/-- Identify each admissible slice with the original physical quotient as
measurable spaces, using the same identification for its measure. -/
def actualWPStableModuliEquiv (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    actualWPModuli g n L ≃ᵐ BorderedWP.Moduli (actualWPPeripheral g n st) L :=
  ActualWPModuliSlice.measurableEquiv (actualWPModuliSlice_stable g n L st hL)

/-- Transport across the slice identification recovers the actual physical
orbifold measure, with the original stabilizer weights. -/
theorem map_actualWPStableModuliEquiv (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L).map (actualWPStableModuliEquiv g n L st hL) =
      actualWPStableMeasure g n st L hL :=
  ActualWPModuliSlice.map_measurableEquiv (actualWPModuliSlice_stable g n L st hL)

/-- Each admissible slice has its actual finite physical WP volume. -/
theorem actualWPModuliMeasure_finite (g n : ℕ) (L : Fin n → ℝ)
    (_st : Stable g n) (_hL : ∀ i, 0 ≤ L i) : actualWPModuliMeasure g n L univ ≠ ⊤ :=
  (actualWPModuliSlice g n L).finite

/-- Assemble the original WP geometry from the actual moduli and measures
using their exact geometric volume equality. -/
def actualWeilPeterssonGeometryOfVolumeComparison {P : PsiTheory}
    (I : IntersectionRealization.{0} P)
    (hVolume : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L univ).toReal =
        ∑ d ∈ degreeTuples g n, geometricBracket (I.classes g n) d *
          ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) :
    WeilPeterssonGeometry.{0, 0} P where
  toIntersectionRealization := I
  Moduli := actualWPModuli
  measurable := actualWPModuliMeasurable
  wpMeasure := actualWPModuliMeasure
  finite_volume := actualWPModuliMeasure_finite
  volume_polynomial := hVolume

end WP.V5.GenuineChildCut
