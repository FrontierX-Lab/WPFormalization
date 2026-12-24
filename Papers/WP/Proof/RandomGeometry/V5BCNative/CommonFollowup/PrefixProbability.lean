import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.ClassicalSpine

/-! Probability normalization on the same actual finite cell law. Infinite
local-product normalization is kept explicitly conditional on its missing
Markov-cylinder identification, never inferred from its name. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

theorem fixedSizeMarked_probability (θ : SpineType) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ.val N) := by
  rw [← legacy_finiteMarkedTreeLaw]
  exact WP.V5.BC.finiteMarkedTreeLaw_probability θ.val N θ.property hN

/-- The unmarked ordinary fixed-size law normalizes by its literal coefficient. -/
theorem fixedSize_probability (θ : SpineType) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (fixedSizeTreeMeasure θ.val N) := by
  have ha0 : treeCoefficient N θ.val ≠ 0 := by
    rw [← legacy_treeCoefficient]
    exact (WP.V5.BC.treeCoefficient_pos _ _ θ.property hN).ne'
  have hat : treeCoefficient N θ.val ≠ ∞ := by
    rw [← legacy_treeCoefficient]
    exact (WP.V5.BC.treeCoefficient_lt_top _ _).ne
  constructor
  rw [fixedSizeTreeMeasure, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  have heq : (∑' s : Shape, (if s.numLeaves = N then
      (cellMeasure θ.val s).map (Sigma.mk s) else 0) univ) = treeCoefficient N θ.val := by
    unfold treeCoefficient
    apply tsum_congr
    intro s
    split_ifs
    · rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ]
      rfl
    · rfl
  rw [heq, smul_eq_mul, ENNReal.inv_mul_cancel ha0 hat]

/-- Finite live mass and the actual early-tip cemetery account for all mass.
The live measure is the actual marked-cell pushforward in the new coordinates. -/
theorem finiteLive_add_cemetery (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    finiteLivePrefixFromCells θ.val N h univ + WP.V5.BC.finiteCemeteryMass θ.val N h = 1 := by
  letI : IsProbabilityMeasure (WP.V5.BC.finitePrefixLaw θ.val N h) :=
    WP.V5.BC.finitePrefixLaw_probability θ.val N h θ.property hN
  have hu := (measure_univ (μ := WP.V5.BC.finitePrefixLaw θ.val N h))
  rw [WP.V5.BC.finitePrefixLaw, Measure.add_apply,
    Measure.map_apply measurable_inr MeasurableSet.univ,
    Measure.smul_apply] at hu
  simpa only [finiteLivePrefixFromCells,
    Measure.map_apply (measurable_legacyPrefixToData h) MeasurableSet.univ,
    preimage_univ, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one] using hu

/-- This theorem does NOT assume that the density measure already has mass one.
It transfers probability only AFTER the exact project cylinder bridge is supplied. -/
theorem infinite_density_probability_of_cylinders (θ : SpineType)
    (S : ClassicalSpineSource θ) (h : ℕ)
    (hMarkov : (WP.V5.BC.infinitePrefixMeasure θ.val h).map (legacyPrefixToData h) =
      prefixMeasure h θ.val) :
    IsProbabilityMeasure (WP.V5.BC.infinitePrefixMeasure θ.val h) := by
  letI : IsProbabilityMeasure (prefixMeasure h θ.val) := prefixMeasure_probability θ S h
  letI : IsProbabilityMeasure ((WP.V5.BC.infinitePrefixMeasure θ.val h).map
      (legacyPrefixToData h)) := by
    rw [hMarkov]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (measurable_legacyPrefixToData h).aemeasurable

end WP.V5.Brownian.BC.Common.Followup
