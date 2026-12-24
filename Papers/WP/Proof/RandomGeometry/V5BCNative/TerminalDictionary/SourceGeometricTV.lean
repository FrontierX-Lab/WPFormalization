import Papers.WP.Proof.Probability.V5MeasureTotalVariation
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.SourceTerminal
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineMixing.ActualGeometricTV

/-! Geometric mixing of the actual BC infinite-spine terminal coordinate.
The ordinary full-side-tree source is fixed by its original finite cylinders. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open WP.V5.Brownian.BC BC.Common SpineKernel SpineMixing

def sourceTerminalLaw (θ:SpineType) (S:ClassicalSpineSource θ) (h:ℕ) :
    ProbabilityMeasure SpineType :=
  ⟨S.probability.map (actualTerminalAngle θ h),by infer_instance⟩

lemma sourceTerminalLaw_eq_iterate (θ:SpineType) (S:ClassicalSpineSource θ) (h:ℕ) :
    sourceTerminalLaw θ S h=terminalTypeLaw h θ := by
  apply Subtype.ext
  exact source_terminal_kernel_power θ S h

theorem actual_bc_terminal_geometric_tv : ∃ ε:ℝ,0<ε ∧ ε≤1 ∧
    (∀ θ:SpineType,ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ) ∧
    (∀ θ:SpineType,∀ S:ClassicalSpineSource θ,∀ h:ℕ,
      WP.V5.Brownian.Classical.totalVariationDistance
        (sourceTerminalLaw θ S h) stationaryTypeLaw≤(1-ε)^h) ∧
    (∀ θ:SpineType,∀ S:ClassicalSpineSource θ,
      Tendsto (fun h:ℕ=>WP.V5.Brownian.Classical.totalVariationDistance
        (sourceTerminalLaw θ S h) stationaryTypeLaw) atTop (𝓝 0)) := by
  obtain ⟨ε,he,he1,hminor,hbound,hlim⟩:=actual_terminal_type_geometric_tv
  refine ⟨ε,he,he1,hminor,?_,?_⟩
  · intro θ S h
    rw [sourceTerminalLaw_eq_iterate]
    exact hbound h θ
  · intro θ S
    simpa only [sourceTerminalLaw_eq_iterate] using hlim θ

theorem actual_bc_source_exists_geometric_tv : ∃ ε:ℝ,0<ε ∧ ε≤1 ∧
    ∀ θ:SpineType,∃ S:ClassicalSpineSource θ,
      (∀ h:ℕ,WP.V5.Brownian.Classical.totalVariationDistance
        (sourceTerminalLaw θ S h) stationaryTypeLaw≤(1-ε)^h) ∧
      Tendsto (fun h:ℕ=>WP.V5.Brownian.Classical.totalVariationDistance
        (sourceTerminalLaw θ S h) stationaryTypeLaw) atTop (𝓝 0) := by
  obtain ⟨ε,he,he1,_,hbound,hlim⟩:=actual_bc_terminal_geometric_tv
  refine ⟨ε,he,he1,?_⟩
  intro θ
  obtain ⟨S⟩:=classical_spine_source_exists θ
  exact ⟨S,hbound θ S,hlim θ S⟩

/-- The actual strict BC terminal type satisfies the original Doeblin
minorization and geometric total variation bound with a single constant
for all initial angles. -/
theorem actual_strict_terminal_geometric_tv : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    (∀ θ : SpineType, ENNReal.ofReal ε • actualStationaryMeasure ≤ actualSpineKernel θ) ∧
    (∀ (θ : SpineType) (h : ℕ),
      WP.V5.Brownian.Classical.measureTotalVariationDistance
        ((SourceConstruction.strictLaw θ).map (actualTerminalAngle θ h))
        actualStationaryMeasure ≤ (1 - ε)^h) ∧
    (∀ θ : SpineType, Tendsto (fun h : ℕ =>
      WP.V5.Brownian.Classical.measureTotalVariationDistance
        ((SourceConstruction.strictLaw θ).map (actualTerminalAngle θ h))
        actualStationaryMeasure) atTop (𝓝 0)) := by
  obtain ⟨ε, hε, hεOne, hMinorization, hBound, hLimit⟩ := actual_bc_terminal_geometric_tv
  refine ⟨ε, hε, hεOne, hMinorization, ?_, ?_⟩
  · intro θ h
    let S : ClassicalSpineSource θ :=
      ⟨SourceConstruction.strictLaw θ, inferInstance, SourceConstruction.strictLaw_cylinders θ⟩
    exact hBound θ S h
  · intro θ
    let S : ClassicalSpineSource θ :=
      ⟨SourceConstruction.strictLaw θ, inferInstance, SourceConstruction.strictLaw_cylinders θ⟩
    exact hLimit θ S

end WP.V5.Brownian.TerminalDictionary
