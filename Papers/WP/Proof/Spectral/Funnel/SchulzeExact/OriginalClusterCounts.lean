import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterLaw

/-! Counts in closed windows for the superposition of the actual primitive spectra. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

open WP.External.PantsCluster Filter

open WP.Critical.PantsCluster (prefixCount)

/-- The actual full primitive pants count m_L; zero at the excluded parent 0. -/
def windowMultiplicity (L : ℝ≥0) (s : ℝ≥0) : ℝ :=
  if hs : 0 < s then (originalTwoCuspMeasure ⟨s, hs⟩ (Iic L)).toReal else 0

lemma windowMultiplicity_pos (L s : ℝ≥0) (hs : 0 < s) :
    windowMultiplicity L s = (originalTwoCuspMeasure ⟨s, hs⟩ (Iic L)).toReal := by
  simp [windowMultiplicity, hs]

lemma windowMultiplicity_nat (L s : ℝ≥0) :
    ∃ n : ℕ, windowMultiplicity L s = n := by
  by_cases hs : 0 < s
  · rw [windowMultiplicity_pos L s hs, ← original_cluster_kernel_measure s hs, kernel_natCard]
    exact ⟨_, ENNReal.toReal_natCast _⟩
  · exact ⟨0, by simp [windowMultiplicity, hs]⟩

lemma windowMultiplicity_nonneg (L s : ℝ≥0) : 0 ≤ windowMultiplicity L s := by
  obtain ⟨n, hn⟩ := windowMultiplicity_nat L s
  rw [hn]; positivity

lemma windowMultiplicity_measurable (L : ℝ≥0) :
    Measurable (windowMultiplicity L) := by
  have hm : Measurable (fun s => PoissonCluster.indexedKernelMeasure
      originalClusterLength s (Iic L)) := by
    simp only [PoissonCluster.indexedKernelMeasure, Measure.sum_apply _ measurableSet_Iic]
    apply Measurable.tsum
    intro γ
    simp only [Measure.dirac_apply' _ measurableSet_Iic]
    exact Measurable.ite (measurableSet_Iic.preimage (length_measurable γ))
      measurable_const measurable_const
  have he : windowMultiplicity L = (Ioi (0 : ℝ≥0)).indicator
      (fun s => (PoissonCluster.indexedKernelMeasure originalClusterLength s (Iic L)).toReal) := by
    funext s
    by_cases hs : 0 < s
    · simp [windowMultiplicity, hs, original_cluster_kernel_measure]
    · simp [windowMultiplicity, Set.indicator, hs]
  rw [he]
  exact hm.ennreal_toReal.indicator measurableSet_Ioi

lemma windowMultiplicity_bound (L : ℝ≥0) :
    ∃ C : ℝ, ∀ s, ‖windowMultiplicity L s‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := cluster_kernel_uniform_bound L
  refine ⟨C.toReal, fun s => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (windowMultiplicity_nonneg L s)]
  by_cases hs : 0 < s
  · rw [windowMultiplicity_pos L s hs, ← original_cluster_kernel_measure s hs]
    exact ENNReal.toReal_mono hC.ne (h s hs)
  · simp [windowMultiplicity, hs]

lemma windowMultiplicity_support
    (L : ℝ≥0) : Function.support (windowMultiplicity L) ⊆ Iic (2*L) := by
  intro s hs
  by_contra hlarge
  have hlt : 2*L < s := lt_of_not_ge hlarge
  have hpos : 0 < s := lt_of_le_of_lt (by positivity) hlt
  have hz := original_two_cusp_prefix_cutoff ⟨s, hpos⟩ L (by exact_mod_cast hlt)
  exact hs (by simp [windowMultiplicity, hpos, hz])

lemma windowMultiplicity_integrable
    (L : ℝ≥0) (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] :
    Integrable (windowMultiplicity L) μ := by
  obtain ⟨C,hC⟩ := windowMultiplicity_bound L
  apply (integrableOn_iff_integrable_of_support_subset
    (windowMultiplicity_support L)).mp
  exact Measure.integrableOn_of_bounded
    (PoissonCluster.isCompact_nnreal_prefix _).measure_lt_top.ne
    (windowMultiplicity_measurable L).aestronglyMeasurable (Eventually.of_forall hC)

lemma clusterMeasure_prefix_integral
    (L : ℝ≥0) (ξ : PointMeasure ℝ≥0) :
    (clusterMeasure ξ.toMeasure (Iic L)).toReal =
      ∫ s, windowMultiplicity L s ∂ξ.toMeasure := by
  rw [clusterMeasure, PoissonCluster.indexedClusterMeasure_apply _
    length_measurable _ _ measurableSet_Iic,
    ← lintegral_indicator measurableSet_Ioi]
  have he : (Ioi (0 : ℝ≥0)).indicator
      (fun s => PoissonCluster.indexedKernelMeasure originalClusterLength s (Iic L)) =
      fun s => ENNReal.ofReal (windowMultiplicity L s) := by
    funext s
    by_cases hs : 0 < s
    · simp only [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ≥0) from hs),
        original_cluster_kernel_measure s hs,
        windowMultiplicity_pos L s hs]
      rw [← original_cluster_kernel_measure s hs, kernel_natCard]
      simp
    · simp [Set.indicator, Set.mem_Ioi, windowMultiplicity, hs]
  rw [he]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (windowMultiplicity_nonneg L))
    (windowMultiplicity_measurable L).aestronglyMeasurable).symm

lemma clusterSuperposition_prefixCount
    (L : ℝ≥0) (p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0) :
    prefixCount L (clusterSuperposition p) =
      prefixCount L p.1 + ∫ s, windowMultiplicity L s ∂p.2.toMeasure := by
  change (p.1.toMeasure (Iic L) + (clusterPointMeasure p.2).toMeasure (Iic L)).toReal = _
  rw [ENNReal.toReal_add (PoissonCluster.isCompact_nnreal_prefix L).measure_lt_top.ne
    (PoissonCluster.isCompact_nnreal_prefix L).measure_lt_top.ne]
  rw [clusterPointMeasure_toMeasure, clusterMeasure_prefix_integral]
  rfl

end WP.V5.Spectral.SchulzeExact
