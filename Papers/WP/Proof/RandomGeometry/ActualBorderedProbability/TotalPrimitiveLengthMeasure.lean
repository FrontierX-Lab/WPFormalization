import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.TotalPrimitiveLengthEvent
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.MeasurableLengthWindows

/-! The primitive length process is jointly Borel on the original mixed
holonomy face and restricts to the same physical measure on each slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENat ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- The actual unmarked point measure on the total face, with the same
coherent-lift physical periods as on each fixed-length quotient. -/
def totalActualPrimitiveLengthMeasure : TotalModuli P Z → Measure ℝ :=
  Quot.lift (fun ρ : TotalRepresentation P Z =>
    let a : MarkedRepresentation P ρ.val.1.val := ⟨ρ.val.2, ρ.property⟩
    actualPrimitiveLengthMeasure P ρ.val.1.val (toModuli a)) (by
      rintro ⟨⟨L, ρ⟩, hρ⟩ ⟨⟨K, σ⟩, hσ⟩ ⟨hL, hOrbit⟩
      change L = K at hL
      subst K
      let a : MarkedRepresentation P L.val := ⟨ρ, hρ⟩
      let b : MarkedRepresentation P L.val := ⟨σ, hσ⟩
      exact congrArg (actualPrimitiveLengthMeasure P L.val)
        (show toModuli a = toModuli b from Quot.sound hOrbit))

theorem totalActualPrimitiveLengthMeasure_moduliSlice (L : LengthFace n Z)
    (x : Moduli P L.val) :
    totalActualPrimitiveLengthMeasure P Z (moduliSlice P L x) =
      actualPrimitiveLengthMeasure P L.val x := by
  induction x using Quot.ind with
  | _ ρ => rfl

private theorem totalModuli_exists_slice (y : TotalModuli P Z) :
    ∃ (L : LengthFace n Z) (x : Moduli P L.val), moduliSlice P L x = y := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
  let a : MarkedRepresentation P ρ.val.1.val := ⟨ρ.val.2, ρ.property⟩
  exact ⟨ρ.val.1, toModuli a, rfl⟩

/-- Joint threshold test for the same curve multiplicities on the actual
varying-length quotient, without a chosen representative. -/
def totalActualPrimitiveLengthCount (I : Set ℝ) (x : TotalModuli P Z) : ℕ∞ :=
  ⨆ k : ℕ, @ite ℕ∞ (x ∈ totalActualPrimitiveLengthEvent P Z (fun _ : Fin k => I))
    (_root_.Classical.propDecidable _) (k : ℕ∞) 0

theorem totalActualPrimitiveLengthCount_moduliSlice (L : LengthFace n Z)
    (I : Set ℝ) (x : Moduli P L.val) :
    totalActualPrimitiveLengthCount P Z I (moduliSlice P L x) =
      actualPrimitiveLengthCount P L.val I x := by
  classical
  have hEvent (k : ℕ) : moduliSlice P L x ∈ totalActualPrimitiveLengthEvent P Z (fun _ : Fin k => I) ↔
      x ∈ actualPrimitiveLengthEvent P L.val (fun _ : Fin k => I) :=
    Set.ext_iff.mp (preimage_totalActualPrimitiveLengthEvent_moduliSlice P Z (fun _ => I) L) x
  unfold totalActualPrimitiveLengthCount actualPrimitiveLengthCount
  congr 1
  funext k
  exact if_congr (hEvent k) rfl rfl

theorem natCast_le_totalActualPrimitiveLengthCount_iff (I : Set ℝ) (x : TotalModuli P Z) (k : ℕ) :
    (k : ℕ∞) ≤ totalActualPrimitiveLengthCount P Z I x ↔
      x ∈ totalActualPrimitiveLengthEvent P Z (fun _ : Fin k => I) := by
  obtain ⟨L, y, rfl⟩ := totalModuli_exists_slice P Z x
  rw [totalActualPrimitiveLengthCount_moduliSlice, natCast_le_actualPrimitiveLengthCount_iff]
  exact (Set.ext_iff.mp
    (preimage_totalActualPrimitiveLengthEvent_moduliSlice P Z (fun _ : Fin k => I) L) y).symm

theorem measurable_totalActualPrimitiveLengthCount (I : Set ℝ) (hI : IsOpen I) :
    Measurable (totalActualPrimitiveLengthCount P Z I) := by
  refine ENat.measurable_iff.mpr fun k => ?_
  have hPre : totalActualPrimitiveLengthCount P Z I ⁻¹' ({(k : ℕ∞)} : Set ℕ∞) =
      totalActualPrimitiveLengthEvent P Z (fun _ : Fin k => I) \
        totalActualPrimitiveLengthEvent P Z (fun _ : Fin (k + 1) => I) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_sdiff,
      ← natCast_le_totalActualPrimitiveLengthCount_iff]
    generalize totalActualPrimitiveLengthCount P Z I x = N
    refine ENat.recTopCoe ?_ (fun j => ?_) N
    · simp
    · rw [ENat.natCast_inj, ENat.natCast_le_natCast, ENat.natCast_le_natCast]
      omega
  rw [hPre]
  exact (isOpen_totalActualPrimitiveLengthEvent P Z _ fun _ => hI).measurableSet.diff
    (isOpen_totalActualPrimitiveLengthEvent P Z _ fun _ => hI).measurableSet

theorem totalActualPrimitiveLengthMeasure_apply (x : TotalModuli P Z) (I : Set ℝ)
    (hI : MeasurableSet I) : totalActualPrimitiveLengthMeasure P Z x I =
      (totalActualPrimitiveLengthCount P Z I x : ℝ≥0∞) := by
  obtain ⟨L, y, rfl⟩ := totalModuli_exists_slice P Z x
  rw [totalActualPrimitiveLengthMeasure_moduliSlice, totalActualPrimitiveLengthCount_moduliSlice,
    actualPrimitiveLengthMeasure_apply P L.val y I hI]

theorem totalActualPrimitiveLengthMeasure_lt_top (x : TotalModuli P Z) (I : Set ℝ)
    (hI : MeasurableSet I) (hBound : BddAbove I) :
    totalActualPrimitiveLengthMeasure P Z x I < ⊤ := by
  obtain ⟨L, y, rfl⟩ := totalModuli_exists_slice P Z x
  rw [totalActualPrimitiveLengthMeasure_moduliSlice]
  exact actualPrimitiveLengthMeasure_lt_top P L.val y I hI hBound

/-- The original varying-length point process is jointly measurable on
its actual face, including simultaneous dependence of all Borel windows. -/
theorem measurable_totalActualPrimitiveLengthMeasure :
    Measurable (totalActualPrimitiveLengthMeasure P Z) := by
  refine measurable_measure_of_open_windows _ (fun I hI => ?_) (fun x a => ?_)
  · simp_rw [totalActualPrimitiveLengthMeasure_apply P Z _ I hI.measurableSet]
    exact (measurable_of_countable (fun k : ℕ∞ => (k : ℝ≥0∞))).comp
      (measurable_totalActualPrimitiveLengthCount P Z I hI)
  · exact totalActualPrimitiveLengthMeasure_lt_top P Z x _ measurableSet_Iio
      ⟨a, fun _ h => le_of_lt h⟩

end WP.V5.Local.BorderedSource
