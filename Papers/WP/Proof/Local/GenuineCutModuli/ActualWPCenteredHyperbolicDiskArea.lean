import Papers.WP.Proof.Geometry.HyperbolicCayleyAxis
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Basic

/-! Small centered Cayley disks have arbitrarily small original
hyperbolic area, uniformly in the moving center. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Metric MeasureTheory WP.Geometry.HyperbolicBoundary
open scoped ENNReal MatrixGroups UpperHalfPlane Pointwise

/-- The actual hyperbolic volume has zero mass at a point. -/
theorem actualWPHyperbolicVolume_singleton (z : ℍ) :
    (volume : Measure ℍ) {z} = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral, image_singleton]
  have hNull : ((volume : Measure ℂ).restrict ({(z : ℂ)} : Set ℂ)) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  rw [hNull, lintegral_zero_measure]

/-- The true centered hyperbolic disks can be made uniformly small in
area, with any prescribed upper bound on the original Cayley radius. -/
theorem exists_actualWPCenteredHyperbolicDiskArea_lt (s : ℝ) (hs : 0 < s)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∀ z : ℍ,
      (volume : Measure ℍ) {y | ‖cayley (z.toSL2R⁻¹ • y)‖ < r} < ε := by
  let _ : TopologicalSpace.PseudoMetrizableSpace ℍ :=
    UpperHalfPlane.isEmbedding_coe.isInducing.pseudoMetrizableSpace
  have hSmall : (volume : Measure ℍ) {UpperHalfPlane.I} < ε := by
    rw [actualWPHyperbolicVolume_singleton]
    exact hε
  obtain ⟨U, hI, hU, hVol⟩ := Set.exists_isOpen_lt_of_lt {UpperHalfPlane.I} ε hSmall
  let E := cayleyHomeomorph
  have hU' : IsOpen (E '' U) := E.isOpenMap U hU
  have hI' : E UpperHalfPlane.I ∈ E '' U := ⟨_, hI (mem_singleton _), rfl⟩
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp (hU'.mem_nhds hI')
  have hZ : (E UpperHalfPlane.I).val = 0 := by
    change cayley UpperHalfPlane.I = 0
    simp [cayley]
  let r := min a s
  have hr : 0 < r := lt_min ha hs
  let B : Set ℍ := {y | ‖cayley y‖ < r}
  have hSub : B ⊆ U := by
    intro y hy
    have hB : E y ∈ ball (E UpperHalfPlane.I) a := by
      change dist (E y).val (E UpperHalfPlane.I).val < a
      rw [hZ, dist_zero_right]
      change ‖cayley y‖ < a
      exact hy.trans_le (min_le_left _ _)
    obtain ⟨x, hx, he⟩ := hA hB
    exact (E.injective he) ▸ hx
  refine ⟨r, hr, min_le_right _ _, fun z => ?_⟩
  let G := Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R
  have hIncl : {y | ‖cayley (z.toSL2R⁻¹ • y)‖ < r} ⊆ G • B := by
    intro w hw
    have hG : G • (z.toSL2R⁻¹ • w) = w := by
      change z.toSL2R • (z.toSL2R⁻¹ • w) = w
      exact smul_inv_smul _ _
    exact ⟨z.toSL2R⁻¹ • w, hw, hG⟩
  calc
    (volume : Measure ℍ) {y | ‖cayley (z.toSL2R⁻¹ • y)‖ < r} ≤ volume (G • B) :=
      measure_mono hIncl
    _ = volume B := by rw [measure_smul]
    _ ≤ volume U := measure_mono hSub
    _ < ε := hVol

end WP.V5.GenuineChildCut
