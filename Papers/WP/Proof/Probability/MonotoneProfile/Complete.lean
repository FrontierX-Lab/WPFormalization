import Papers.WP.Proof.Probability.MonotoneProfile.SupportedCriterion
import Papers.WP.Proof.Probability.MonotoneProfile.FiniteMesh
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Original finite-mesh profile law upgrade, with varying probability spaces. -/
noncomputable section
namespace WP.V5.Brownian
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

theorem monotone_profile_law_upgrade_proved {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (V : (n : ℕ) → Ω n → C(ℝ≥0, ℝ)) (Z : Ωlimit → C(ℝ≥0, ℝ))
    (hV : ∀ n, AEMeasurable (V n) (P n)) (hZ : AEMeasurable Z Q)
    (hmono : ∀ n, ∀ᵐ ω ∂P n, Monotone (V n ω))
    (hfinite : ∀ d : ℕ, ∀ times : Fin d → ℝ≥0,
      WP.Probability.LawConverges P (fun n ω i => V n ω (times i)) Q
        (fun ω i => Z ω (times i))) :
    WP.Probability.LawConverges P V Q Z := by
  let μ : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ) := fun n =>
    ⟨(P n).map (V n), inferInstance⟩
  let ν : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨Q.map Z, inferInstance⟩
  have heval (t : ℝ≥0) : Continuous (fun f : C(ℝ≥0, ℝ) => f t) :=
    continuous_eval_const t
  have hmonoMeas : MeasurableSet {f : C(ℝ≥0, ℝ) | Monotone f} :=
    (isClosed_monotone.preimage (continuous_pi heval)).measurableSet
  have hs (n : ℕ) : ∀ᵐ (f : C(ℝ≥0, ℝ)) ∂(μ n : Measure C(ℝ≥0, ℝ)), Monotone f :=
    (ae_map_iff (hV n) hmonoMeas).mpr (hmono n)
  have hLaw : Tendsto μ atTop (𝓝 ν) := by
    apply WP.Probability.MonotoneProfile.probabilityMeasure_tendsto_of_supported_finite_coordinates
      (E := C(ℝ≥0, ℝ)) (I := ℝ≥0) (fun f t => f t) heval {f | Monotone f}
      WP.Probability.MonotoneProfile.local_monotone_open_cylinder μ ν hs
    intro d times
    let ev : C(ℝ≥0, ℝ) → Fin d → ℝ := fun f i => f (times i)
    have hc : Continuous ev := continuous_pi (fun i => heval (times i))
    have hmap (n : ℕ) : (μ n).map ev =
        (⟨(P n).map (fun ω i => V n ω (times i)), inferInstance⟩ :
          ProbabilityMeasure (Fin d → ℝ)) := by
      apply Subtype.ext
      exact AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (hV n)
    have hmaplim : ν.map ev =
        (⟨Q.map (fun ω i => Z ω (times i)), inferInstance⟩ :
          ProbabilityMeasure (Fin d → ℝ)) := by
      apply Subtype.ext
      exact AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable hZ
    have hdist := (WP.Probability.lawConverges_iff_tendstoInDistribution
      P (fun n ω i => V n ω (times i)) Q (fun ω i => Z ω (times i))
      (fun n => hc.measurable.comp_aemeasurable (hV n))
      (hc.measurable.comp_aemeasurable hZ)).mp (hfinite d times)
    change Tendsto (fun n => (μ n).map ev) atTop (𝓝 (ν.map ev))
    simpa only [hmap, hmaplim] using hdist.tendsto
  apply (WP.Probability.lawConverges_iff_tendstoInDistribution P V Q Z hV hZ).mpr
  exact ⟨hV, hZ, hLaw⟩

end WP.V5.Brownian
