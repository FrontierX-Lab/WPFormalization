import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterCounts

/-! All moments and the exact excess in variance for the literal primitive counts. -/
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

open WP.External ProbabilityTheory
open WP.Critical.PantsCluster (prefixCount prefixCount_measurable prefixCount_poisson_moments)

lemma windowMultiplicity_sq_integrable (L : ℝ≥0) (μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure μ] : Integrable (fun s => (windowMultiplicity L s)^2) μ := by
  obtain ⟨C,hC⟩ := windowMultiplicity_bound L
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (fun s => (windowMultiplicity L s)^2) ⊆ Iic (2*L) from by
      intro s hs
      exact windowMultiplicity_support L (by
        intro hz; exact hs (by simp [hz])))).mp
  refine Measure.integrableOn_of_bounded (M := C ^ 2)
    (PoissonCluster.isCompact_nnreal_prefix _).measure_lt_top.ne
    ((windowMultiplicity_measurable L).pow_const 2).aestronglyMeasurable (Eventually.of_forall ?_)
  intro s
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC s) _

lemma clusterWindow_allMoments
    (ν μ : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure μ]
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hN : IsPoissonPointProcessLaw ℝ≥0 ν QN) (hP : IsPoissonPointProcessLaw ℝ≥0 μ QP)
    (L : ℝ≥0) (n : ℕ) :
    MemLp (prefixCount L) n (clusterSuperpositionLaw QN QP) := by
  have hN' := (prefixCount_poisson_moments ν QN hN L).1 n
  have hP' := (poissonIntegralMomentsProducer.moments μ QP hP _
    (windowMultiplicity_measurable L)
    (windowMultiplicity_bound L) ⟨2*L, windowMultiplicity_support L⟩).1 n
  rw [clusterSuperpositionLaw_toMeasure]
  apply (memLp_map_measure_iff (prefixCount_measurable L).aestronglyMeasurable
    (clusterSuperposition_measurable).aemeasurable).mpr
  simp only [Function.comp_def, clusterSuperposition_prefixCount]
  exact
    (hN'.comp_fst (QP : Measure (PointMeasure ℝ≥0))).add
      (hP'.comp_snd (QN : Measure (PointMeasure ℝ≥0)))

lemma clusterWindow_overdispersion
    (ν μ : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure μ]
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hN : IsPoissonPointProcessLaw ℝ≥0 ν QN) (hP : IsPoissonPointProcessLaw ℝ≥0 μ QP)
    (L : ℝ≥0) :
    variance (prefixCount L) (clusterSuperpositionLaw QN QP) -
      (∫ ξ, prefixCount L ξ ∂clusterSuperpositionLaw QN QP) =
    ∫ s, windowMultiplicity L s * (windowMultiplicity L s - 1) ∂μ := by
  obtain ⟨hNm,hNe,hNv⟩ := prefixCount_poisson_moments ν QN hN L
  obtain ⟨hPm,hPe,hPv⟩ := poissonIntegralMomentsProducer.moments μ QP hP _
    (windowMultiplicity_measurable L)
    (windowMultiplicity_bound L) ⟨2*L, windowMultiplicity_support L⟩
  rw [clusterSuperpositionLaw_toMeasure, variance_map (prefixCount_measurable L).aemeasurable
    (clusterSuperposition_measurable).aemeasurable,
    integral_map (clusterSuperposition_measurable).aemeasurable
      (prefixCount_measurable L).aestronglyMeasurable]
  simp only [Function.comp_def, clusterSuperposition_prefixCount]
  have hiN : Integrable (fun p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0 => prefixCount L p.1)
      ((QN : Measure (PointMeasure ℝ≥0)).prod QP) :=
    ((hNm 1).integrable (by norm_num)).comp_fst _
  have hiP : Integrable (fun p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0 =>
      ∫ s, windowMultiplicity L s ∂p.2.toMeasure)
      ((QN : Measure (PointMeasure ℝ≥0)).prod QP) :=
    ((hPm 1).integrable (by norm_num)).comp_snd _
  rw [variance_add_prod (hNm 2) (hPm 2), integral_add hiN hiP,
    integral_fun_fst, integral_fun_snd (fun ξ : PointMeasure ℝ≥0 =>
      ∫ s, windowMultiplicity L s ∂ξ.toMeasure)]
  simp only [probReal_univ, one_smul, hNe, hNv, hPe, hPv]
  have he : (fun s => windowMultiplicity L s * (windowMultiplicity L s - 1)) =
      fun s => (windowMultiplicity L s)^2 - windowMultiplicity L s := by
    funext s; ring
  rw [he, integral_sub (windowMultiplicity_sq_integrable L μ)
    (windowMultiplicity_integrable L μ)]
  ring

end WP.V5.Spectral.SchulzeExact
