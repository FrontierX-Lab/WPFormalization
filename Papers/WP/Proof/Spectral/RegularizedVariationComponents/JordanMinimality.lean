import Papers.WP.Proof.Spectral.RegularizedVariationComponents.SignedCompactExt

/-! The finite Hahn--Jordan parts are dominated measure by measure by
any positive finite difference representation. This is proved from the
actual Hahn null set, rather than inferred from a total-mass inequality. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

theorem finiteJordan_negative_le (μ ν : Measure ℝ≥0)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≤ ν := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  obtain ⟨S, hS, hpos, hneg⟩ := s.toJordanDecomposition.mutuallySingular
  have hrestrict : s.toJordanDecomposition.negPart.restrict S =
      s.toJordanDecomposition.negPart :=
    Measure.restrict_eq_self_of_ae_mem (by simpa only [ae_iff, compl_def] using hneg)
  apply Measure.le_iff.2
  intro A hA
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  change s.toJordanDecomposition.negPart.real A ≤ ν.real A
  have hnA : s.toJordanDecomposition.negPart.real A =
      s.toJordanDecomposition.negPart.real (A ∩ S) := by
    have hh := congrArg (fun m : Measure ℝ≥0 => m.real A) hrestrict
    change ((s.toJordanDecomposition.negPart.restrict S) A).toReal = _ at hh
    rw [Measure.restrict_apply hA] at hh
    exact hh.symm
  have hpA : s.toJordanDecomposition.posPart.real (A ∩ S) = 0 := by
    rw [Measure.real, measure_mono_null inter_subset_right hpos, ENNReal.toReal_zero]
  have hJ := s.apply_eq_posPart_real_sub_negPart_real (hA.inter hS)
  have hvalue : s (A ∩ S) = μ.real (A ∩ S) - ν.real (A ∩ S) :=
    Measure.toSignedMeasure_sub_apply (hA.inter hS)
  have hμ : 0 ≤ μ.real (A ∩ S) := ENNReal.toReal_nonneg
  have hν : ν.real (A ∩ S) ≤ ν.real A := measureReal_mono inter_subset_left
  rw [hpA] at hJ
  rw [hnA]
  linarith

theorem finiteJordan_positive_le (μ ν : Measure ℝ≥0)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart ≤ μ := by
  have h := finiteJordan_negative_le ν μ
  have he : ν.toSignedMeasure - μ.toSignedMeasure =
      -(μ.toSignedMeasure - ν.toSignedMeasure) := by abel
  rw [he, SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_negPart] at h
  exact h

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
