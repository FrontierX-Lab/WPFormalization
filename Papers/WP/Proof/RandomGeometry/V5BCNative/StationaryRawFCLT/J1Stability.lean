import Papers.WP.Proof.Probability.V5ExpectedDistanceStability.WeakStability
import Papers.WP.Proof.Probability.V5SpineMetricProposal.Target

/-! OWN normal-carrier transfer. The exact metric candidate is explicit until
its separate classical review or proof; it is not a desired BC law premise. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryRawFCLT
open WP.Probability WP.Probability.SpineClassicalProposal WP.Probability.SpineMetricProposal

lemma j1_lawConverges_of_expected_error_of_opens [OpensMeasurableSpace Path]
    (hmetric : J1LiteralMetricTarget)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → Path) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → Path) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hXY : ∀ n ω, j1EDist (X n ω) (Y n ω) ≤ ENNReal.ofReal (U n ω))
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z := by
  obtain ⟨m,hm,hmt⟩ := hmetric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (x y : Path) : edist x y=j1EDist x y := congrFun (congrFun hm x) y
  have hb (n : ℕ) (ω : Ω n) : dist (X n ω) (Y n ω) ≤ U n ω := by
    apply (ENNReal.ofReal_le_ofReal_iff (hU0 n ω)).mp
    rw [← edist_dist,hd]
    exact hXY n ω
  exact ExpectedDistanceStability.lawConverges_of_expected_distance_of_opens
    μ X Y Q Z hX hY hZ U hU hb hmean hLaw

lemma j1_lawConverges_of_expected_error (hFacts : J1ClassicalFacts)
    (hmetric : J1LiteralMetricTarget)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → Path) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → Path) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hXY : ∀ n ω, j1EDist (X n ω) (Y n ω) ≤ ENNReal.ofReal (U n ω))
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z := by
  let : BorelSpace Path := hFacts.1
  exact j1_lawConverges_of_expected_error_of_opens hmetric
    μ X Y Q Z hX hY hZ U hU hU0 hXY hmean hLaw

end WP.V5.Brownian.BC.StationaryRawFCLT
