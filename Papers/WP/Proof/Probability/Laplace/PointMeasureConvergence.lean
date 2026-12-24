import Papers.WP.Proof.Probability.Laplace.CompactMoments
import Papers.WP.Proof.Probability.Laplace.InducingLaw
import Papers.WP.Proof.Probability.Laplace.FiniteProducts
import Papers.WP.Proof.External.PointMeasureLaplaceConvergence

noncomputable section
universe u v
namespace WP.Probability
open MeasureTheory Filter Set Topology
open scoped Topology CompactlySupported NNReal

/-- Laplace convergence on the original nonnegative compact tests determines
weak convergence of arbitrary probability laws on the genuine point-measure space. -/
theorem probabilityMeasure_tendsto_of_pointMeasureLaplace
    {μ : ℕ → ProbabilityMeasure (PointMeasure ℝ≥0)}
    {ν : ProbabilityMeasure (PointMeasure ℝ≥0)}
    (h : ∀ f : C_c(ℝ≥0, ℝ), (∀ x, 0 ≤ f x) →
      Tendsto (fun n => ∫ ξ, PoissonCluster.laplaceObservable f ξ ∂(μ n)) atTop
        (𝓝 (∫ ξ, PoissonCluster.laplaceObservable f ξ ∂ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  obtain ⟨J, hJ, hq⟩ := exists_countable_laplaceCoordinates
  let : Countable J := hJ.to_subtype
  let q : PointMeasure ℝ≥0 → CompactCube J := fun ξ f => pointMeasureLaplaceCoordinates ξ f.val
  have hqi : IsInducing q := hq
  apply probabilityMeasure_tendsto_of_map_isInducing hqi
  apply probabilityMeasure_tendsto_cube_of_monomial_moments
  intro s a
  let f : NonnegativeCompactTest := nonnegativeTestSum s a (fun i : J => i.val)
  have hm : Continuous (fun p : CompactCube J => ∏ i ∈ s, (p i : ℝ) ^ a i) := by fun_prop
  have he (ρ : ProbabilityMeasure (PointMeasure ℝ≥0)) :
      (∫ p, ∏ i ∈ s, (p i : ℝ) ^ a i ∂(ρ.map q : Measure (CompactCube J))) =
        ∫ ξ, PoissonCluster.laplaceObservable f.val ξ ∂ρ := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hqi.continuous.measurable.aemeasurable
      hm.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ =>
      pointMeasureLaplaceCoordinates_finset_prod_pow s a (fun i : J => i.val) ξ
  simp_rw [he]
  exact h f.val f.property

/-- The probability-law criterion transferred to random variables on varying
probability spaces. All measurability is for the original vague Borel structure. -/
theorem lawConverges_of_pointMeasureLaplace
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type v} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → PointMeasure ℝ≥0)
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q] (Z : Ωlimit → PointMeasure ℝ≥0)
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hZ : AEMeasurable Z Q)
    (h : ∀ f : C_c(ℝ≥0, ℝ), (∀ x, 0 ≤ f x) →
      Tendsto (fun n => ∫ ω, PoissonCluster.laplaceObservable f (X n ω) ∂μ n) atTop
        (𝓝 (∫ ω, PoissonCluster.laplaceObservable f (Z ω) ∂Q))) :
    LawConverges μ X Q Z := by
  let P (n : ℕ) : ProbabilityMeasure (PointMeasure ℝ≥0) := ⟨(μ n).map (X n), inferInstance⟩
  let R : ProbabilityMeasure (PointMeasure ℝ≥0) := ⟨Q.map Z, inferInstance⟩
  have hPR : Tendsto P atTop (𝓝 R) := by
    apply probabilityMeasure_tendsto_of_pointMeasureLaplace
    intro f hf
    have hm : AEStronglyMeasurable (PoissonCluster.laplaceObservable f) (Q.map Z) :=
      (PoissonCluster.pointMeasureLaplaceTest f hf).continuous.measurable.aestronglyMeasurable
    have hen (n : ℕ) :
        (∫ ξ, PoissonCluster.laplaceObservable f ξ ∂(P n)) =
          ∫ ω, PoissonCluster.laplaceObservable f (X n ω) ∂μ n := by
      exact integral_map (hX n)
        (PoissonCluster.pointMeasureLaplaceTest f hf).continuous.measurable.aestronglyMeasurable
    have heR : (∫ ξ, PoissonCluster.laplaceObservable f ξ ∂R) =
        ∫ ω, PoissonCluster.laplaceObservable f (Z ω) ∂Q := integral_map hZ hm
    simpa only [hen, heR] using h f hf
  intro f
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPR f
  have hen (n : ℕ) : (∫ ξ, f ξ ∂(P n)) = ∫ ω, f (X n ω) ∂μ n :=
    integral_map (hX n) f.continuous.measurable.aestronglyMeasurable
  have heR : (∫ ξ, f ξ ∂R) = ∫ ω, f (Z ω) ∂Q :=
    integral_map hZ f.continuous.measurable.aestronglyMeasurable
  simpa only [hen, heR] using hc

/-- Exact original stage-one interface, including merely eventual probability
and a.e. measurability hypotheses and distinct source universes. -/
theorem pointMeasureLaplaceConvergence_proved :
    WP.External.PointMeasureLaplaceConvergence.{u,v} := by
  intro Ω mΩ Ωlimit mΩlimit μ X Q hQ Z hμ hX hZ hLaplace
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.and hX)
  let μtail : (n : ℕ) → Measure (Ω (n + N)) := fun n => μ (n + N)
  let Xtail : (n : ℕ) → Ω (n + N) → PointMeasure ℝ≥0 := fun n => X (n + N)
  let (n : ℕ) : IsProbabilityMeasure (μtail n) := (hN (n + N) (Nat.le_add_left N n)).1
  have hXtail (n : ℕ) : AEMeasurable (Xtail n) (μtail n) :=
    (hN (n + N) (Nat.le_add_left N n)).2
  have ht : LawConverges μtail Xtail Q Z :=
    lawConverges_of_pointMeasureLaplace μtail Xtail Q Z hXtail hZ
      (fun f hf => (tendsto_add_atTop_iff_nat N).mpr (hLaplace f hf))
  exact fun f => (tendsto_add_atTop_iff_nat N).mp (ht f)

end WP.Probability
