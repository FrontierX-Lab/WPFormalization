import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells

/-! The literal BC root bias on actual native root patches is bounded away
from zero on its true raw support. No published-law identification is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootBias
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor NativeQ

theorem rootBias_lower (p : PatchShape) (hp : 0<associatedCount p) : (1:ℝ)/3 ≤ rootBias p := by
  have hd := totalDegree_ge_two p
  have he := associatedCount_degree_formula p
  have hr := redBit_le_one p
  have hn : VertexRoot.totalDegree p ≤ 3*associatedCount p := by omega
  have hdR : (0:ℝ)<VertexRoot.totalDegree p := by exact_mod_cast (by omega : 0<VertexRoot.totalDegree p)
  unfold rootBias
  apply (le_div_iff₀ hdR).mpr
  have hR : (VertexRoot.totalDegree p:ℝ) ≤ 3*(associatedCount p:ℝ) := by exact_mod_cast hn
  linarith

theorem raw_rootPatch_empty : rootPatchMeasure emptyRootSeeds = 0 := by
  classical
  rw [rootPatchMeasure,Measure.sum_apply _ measurable_emptyRootSeeds]
  apply ENNReal.tsum_eq_zero.mpr
  intro p
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) measurable_emptyRootSeeds]
  by_cases hp : associatedCount p = 0
  · rw [no_interior_patch_measure_zero p hp]
    simp
  · have he : (fun x : Coordinates p.shape => (⟨p,x⟩ : RootBlobSeed)) ⁻¹' emptyRootSeeds = ∅ := by
      ext x
      simp [emptyRootSeeds,hp]
    rw [he,measure_empty,mul_zero]

theorem raw_rootPatch_ae_interior : ∀ᵐ d ∂rootPatchMeasure, 0<associatedCount d.1 := by
  rw [ae_iff]
  have he : {d : RootBlobSeed | ¬0<associatedCount d.1} = emptyRootSeeds := by
    ext d
    simp [emptyRootSeeds]
  rw [he,raw_rootPatch_empty]

theorem biased_le_raw : biasedRootPatchMeasure ≤ rootPatchMeasure := by
  have h : biasedRootPatchMeasure ≤ rootPatchMeasure.withDensity (1 : RootBlobSeed → ℝ≥0∞) :=
    withDensity_mono (Eventually.of_forall (fun d => by
      change ENNReal.ofReal (rootBias d.1) ≤ (1:ℝ≥0∞)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (rootBias_bounds d.1).2))
  simpa only [withDensity_one] using h

theorem raw_le_three_biased : rootPatchMeasure ≤ (3:ℝ≥0∞) • biasedRootPatchMeasure := by
  have h : ∀ᵐ d ∂rootPatchMeasure,
      (1:ℝ≥0∞) ≤ 3*ENNReal.ofReal (rootBias d.1) := by
    filter_upwards [raw_rootPatch_ae_interior] with d hd
    have he : (1:ℝ) ≤ 3*rootBias d.1 := by have := rootBias_lower d.1 hd; linarith
    have hmul := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)] at hmul
    simpa only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using hmul
  have hμ := withDensity_mono h
  change rootPatchMeasure.withDensity (1 : RootBlobSeed → ℝ≥0∞) ≤
    rootPatchMeasure.withDensity ((3:ℝ≥0∞) • (fun d : RootBlobSeed => ENNReal.ofReal (rootBias d.1))) at hμ
  rw [withDensity_one,withDensity_smul _ measurable_rootBias] at hμ
  exact hμ

theorem raw_mass_ne_top_iff : rootPatchMeasure univ ≠ ∞ ↔ biasedRootPatchMeasure univ ≠ ∞ := by
  constructor
  · intro h
    exact ne_top_of_le_ne_top h (Measure.le_iff.mp biased_le_raw univ MeasurableSet.univ)
  · intro h
    have hb := Measure.le_iff.mp raw_le_three_biased univ MeasurableSet.univ
    rw [Measure.smul_apply,smul_eq_mul] at hb
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) h) hb

end WP.V5.Brownian.BC.RootBias
