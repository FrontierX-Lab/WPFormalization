import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSeriesIdentification

/-! Literal normalization of the original finite, marked and critical measures.
All denominators and critical total mass are proved on the SAME actual cells. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP CoefficientRoot Set Filter MeasureTheory
open scoped Topology ENNReal

lemma actual_uniformTip_univ (s:Shape) : uniformTip s univ=1 := by
  have hc:(Measure.count:Measure (Fin s.numLeaves)) univ=(s.numLeaves:ℝ≥0∞):=by simp
  rw [uniformTip,Measure.smul_apply,smul_eq_mul,hc]
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast (BinaryTree.numLeaves_pos s).ne'
  · exact ENNReal.natCast_ne_top _

lemma actual_fixedSizeTreeMeasure_univ (θ:ℝ) (N:ℕ) :
    fixedSizeTreeMeasure θ N univ=(treeCoefficient N θ)⁻¹*treeCoefficient N θ := by
  classical
  rw [fixedSizeTreeMeasure,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
  congr 1
  unfold treeCoefficient
  apply tsum_congr
  intro s
  by_cases hs:s.numLeaves=N
  · simp only [hs,↓reduceIte]
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ,preimage_univ]
  · simp [hs]

lemma actual_fixedSizeMarkedTreeMeasure_univ (θ:ℝ) (N:ℕ) :
    fixedSizeMarkedTreeMeasure θ N univ=(treeCoefficient N θ)⁻¹*treeCoefficient N θ := by
  classical
  rw [fixedSizeMarkedTreeMeasure,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
  congr 1
  unfold treeCoefficient
  apply tsum_congr
  intro s
  by_cases hs:s.numLeaves=N
  · simp only [hs,↓reduceIte]
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ,preimage_univ,
      ←univ_prod_univ,Measure.prod_prod,actual_uniformTip_univ,mul_one]
  · simp [hs]

lemma actual_criticalTreeMeasure_univ (θ:ℝ) :
    criticalTreeMeasure θ univ=(ENNReal.ofReal (Fcrit θ))⁻¹*treeSeries xiCrit θ := by
  classical
  rw [criticalTreeMeasure,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,
    actual_treeSeries_dictionary,weightedActualCells]
  congr 1
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ,preimage_univ,
    actual_cellMeasure_dictionary]

lemma actual_fixedSizeTreeMeasure_probability (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) : IsProbabilityMeasure (fixedSizeTreeMeasure θ N) := by
  constructor
  rw [actual_fixedSizeTreeMeasure_univ]
  have hp:=actual_coefficient_finite_positive θ hθ N hN
  exact ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne

lemma actual_fixedSizeMarkedTreeMeasure_probability (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) : IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ N) := by
  constructor
  rw [actual_fixedSizeMarkedTreeMeasure_univ]
  have hp:=actual_coefficient_finite_positive θ hθ N hN
  exact ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne

lemma actual_criticalTreeMeasure_probability (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    IsProbabilityMeasure (criticalTreeMeasure θ) := by
  constructor
  rw [actual_criticalTreeMeasure_univ,actual_critical_series_identification θ hθ]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩)).ne'
    ENNReal.ofReal_ne_top

theorem actual_finite_and_critical_probability (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) :
    IsProbabilityMeasure (fixedSizeTreeMeasure θ N) ∧
      IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ N) ∧
      IsProbabilityMeasure (criticalTreeMeasure θ) :=
  ⟨actual_fixedSizeTreeMeasure_probability θ hθ N hN,
    actual_fixedSizeMarkedTreeMeasure_probability θ hθ N hN,
    actual_criticalTreeMeasure_probability θ hθ⟩

end WP.V5.Brownian.BC.CriticalNormalization
