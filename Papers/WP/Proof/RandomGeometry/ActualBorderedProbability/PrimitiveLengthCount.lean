import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthEvent

/-! The original primitive geodesic count in one open physical length
window, as a measurable random variable on fixed-length WP moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENat ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)

private theorem primitive_length_event_antitone (I : Set ℝ) {j k : ℕ} (hjk : j ≤ k) :
    actualPrimitiveLengthEvent P L (fun _ : Fin k => I) ⊆
      actualPrimitiveLengthEvent P L (fun _ : Fin j => I) := by
  intro x
  induction x using Quot.ind with
  | _ ρ =>
    change MarkedPrimitiveLengthTuple ρ (fun _ : Fin k => I) →
      MarkedPrimitiveLengthTuple ρ (fun _ : Fin j => I)
    rintro ⟨a, hPrim, hDistinct, hLength⟩
    let e := Fin.castLEEmb hjk
    exact ⟨a ∘ e, fun i => hPrim (e i),
      fun i j hij => hDistinct (e i) (e j) (fun h => hij (e.injective h)),
      fun i => hLength (e i)⟩

private theorem primitive_length_event_zero (I : Set ℝ) (x : Moduli P L) :
    x ∈ actualPrimitiveLengthEvent P L (fun _ : Fin 0 => I) := by
  induction x using Quot.ind with
  | _ ρ =>
    change MarkedPrimitiveLengthTuple ρ (fun _ : Fin 0 => I)
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0

/-- The number of distinct unoriented primitive closed geodesics with
length in `I`. The supremum records arbitrarily large finite sets by `⊤`. -/
def actualPrimitiveLengthCount (I : Set ℝ) (x : Moduli P L) : ℕ∞ :=
  ⨆ k : ℕ, @ite ℕ∞ (x ∈ actualPrimitiveLengthEvent P L (fun _ : Fin k => I))
    (_root_.Classical.propDecidable _) (k : ℕ∞) 0

/-- A finite threshold is attained precisely when the same actual
surface carries a tuple of that many distinct primitive classes. -/
theorem natCast_le_actualPrimitiveLengthCount_iff (I : Set ℝ) (x : Moduli P L) (k : ℕ) :
    (k : ℕ∞) ≤ actualPrimitiveLengthCount P L I x ↔
      x ∈ actualPrimitiveLengthEvent P L (fun _ : Fin k => I) := by
  classical
  constructor
  · cases k with
    | zero => exact fun _ => primitive_length_event_zero P L I x
    | succ k =>
      intro hCount
      by_contra hMissing
      have hBound : actualPrimitiveLengthCount P L I x ≤ (k : ℕ∞) := by
        unfold actualPrimitiveLengthCount
        apply iSup_le
        intro j
        split_ifs with hPresent
        · apply ENat.natCast_le_natCast.mpr
          by_contra hj
          have hkj : k + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_not_ge hj)
          exact hMissing (primitive_length_event_antitone P L I hkj hPresent)
        · exact bot_le
      exact (Nat.not_succ_le_self k) (ENat.natCast_le_natCast.mp (hCount.trans hBound))
  · intro hPresent
    unfold actualPrimitiveLengthCount
    exact le_iSup_of_le k (by simp only [hPresent, ite_true, le_refl])

private theorem preimage_actualPrimitiveLengthCount_singleton (I : Set ℝ) (k : ℕ) :
    actualPrimitiveLengthCount P L I ⁻¹' ({(k : ℕ∞)} : Set ℕ∞) =
      actualPrimitiveLengthEvent P L (fun _ : Fin k => I) \
        actualPrimitiveLengthEvent P L (fun _ : Fin (k + 1) => I) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_sdiff,
    ← natCast_le_actualPrimitiveLengthCount_iff]
  generalize actualPrimitiveLengthCount P L I x = N
  refine ENat.recTopCoe ?_ (fun j => ?_) N
  · simp
  · rw [ENat.natCast_inj, ENat.natCast_le_natCast, ENat.natCast_le_natCast]
    omega

theorem measurable_actualPrimitiveLengthCount (I : Set ℝ) (hI : IsOpen I) :
    Measurable (actualPrimitiveLengthCount P L I) := by
  refine ENat.measurable_iff.mpr fun k => ?_
  rw [preimage_actualPrimitiveLengthCount_singleton]
  exact (isOpen_actualPrimitiveLengthEvent P L _ fun _ => hI).measurableSet.diff
    (isOpen_actualPrimitiveLengthEvent P L _ fun _ => hI).measurableSet

/-- The count law uses the actual orbifold WP probability. Its tail is
the normalized WP mass of the corresponding original finite-tuple event. -/
theorem actual_primitive_length_count_probability
    {g : ℕ} {D : ReferencePants R P g} {F : ClassicalFNCoordinates D L}
    {M : WPSource.GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) (hFinite : ν univ ≠ ⊤)
    (I : Set ℝ) (hI : IsOpen I) :
    let f := actualPrimitiveLengthCount P L I
    let μ := (ν univ)⁻¹ • ν
    IsProbabilityMeasure (μ.map f) ∧
      ∀ k : ℕ, (μ.map f) (Ici (k : ℕ∞)) =
        (ν univ)⁻¹ * ν (actualPrimitiveLengthEvent P L (fun _ : Fin k => I)) := by
  intro f μ
  let : IsProbabilityMeasure μ := orbifoldMeasureCharts_normalized_probability O hFinite
  have hf : Measurable f := measurable_actualPrimitiveLengthCount P L I hI
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, fun k => ?_⟩
  have hEvent : f ⁻¹' Ici (k : ℕ∞) = actualPrimitiveLengthEvent P L (fun _ : Fin k => I) := by
    ext x
    exact natCast_le_actualPrimitiveLengthCount_iff P L I x k
  rw [Measure.map_apply hf (MeasurableSet.of_discrete (s := Ici (k : ℕ∞))), hEvent]
  exact Measure.smul_apply _ _ _

end WP.V5.Local.BorderedWP
