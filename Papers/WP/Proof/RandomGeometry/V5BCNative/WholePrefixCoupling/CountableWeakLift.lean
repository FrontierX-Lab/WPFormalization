import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.CountableLift
import Papers.WP.Proof.Probability.V5BrownianClassicalStatements
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A weakly selected subsequence of original finite observations keeps
the literal prelimit raw samples under the classical Skorokhod law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory Topology

namespace WP.V5.Brownian.BC.WholePrefixCoupling

/-- Extract and lift a tight sequence of observed probability laws. On the
resulting same probability space the raw coordinate has its exact input
law, and its actual observation converges almost surely. -/
theorem exists_raw_coupling_subsequence_of_observation_tight
    {A E : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure A) (f : ℕ → A → E) (hf : ∀ n, Measurable (f n))
    (hT : IsTightMeasureSet (range (fun n => (μ n).toMeasure.map (f n)))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ Q : ProbabilityMeasure (((ℕ→E)×E)×(ℕ→A)), ∃ ν : ProbabilityMeasure E,
        Tendsto (fun n => (μ (k n)).map (f (k n))) atTop (𝓝 ν) ∧
        Q.toMeasure.map (fun p => p.1.2) = ν.toMeasure ∧
        (∀ n, Q.toMeasure.map (fun p => p.2 n) = (μ (k n)).toMeasure) ∧
        ∀ᵐ p ∂ Q.toMeasure, Tendsto (fun n => f (k n) (p.2 n)) atTop (𝓝 p.1.2) := by
  let P (n : ℕ) := (μ n).map (f n)
  have hT' : IsTightMeasureSet {((p : ProbabilityMeasure E) : Measure E) | p ∈ range P} := by
    convert hT using 1
    ext p
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  have hK := isCompact_closure_of_isTightMeasureSet hT'
  obtain ⟨ν,_,k,hk,hWeak⟩ := hK.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  obtain ⟨R,hLaw,hLimLaw,hA⟩ := WP.V5.Brownian.Classical.skorokhod_representation
    (P ∘ k) ν hWeak
  let v (n : ℕ) (p : (ℕ→E)×E) := p.1 n
  have hv (n : ℕ) : Measurable (v n) := (measurable_pi_apply n).comp measurable_fst
  obtain ⟨Q,hQ,hR,hTrees,hJoint⟩ := exists_countable_graph_lift R.toMeasure
    (fun n => (μ (k n)).toMeasure) (f ∘ k) v (fun n => hf (k n)) hv hLaw
  refine ⟨k,hk,⟨Q,hQ⟩,ν,hWeak,?_,hTrees,?_⟩
  · change Q.map (Prod.snd ∘ Prod.fst) = ν.toMeasure
    rw [←Measure.map_map measurable_snd measurable_fst,hR,hLimLaw]
  · change ∀ᵐ p ∂ Q, Tendsto (fun n => f (k n) (p.2 n)) atTop (𝓝 p.1.2)
    have hLift : ∀ᵐ p ∂ Q, Tendsto p.1.1 atTop (𝓝 p.1.2) := by
      have h : ∀ᵐ p ∂ Q.map Prod.fst, Tendsto p.1 atTop (𝓝 p.2) := by rw [hR]; exact hA
      exact ae_of_ae_map (μ:=Q) (p:=fun p : (ℕ→E)×E => Tendsto p.1 atTop (𝓝 p.2))
        measurable_fst.aemeasurable h
    filter_upwards [hJoint,hLift] with p hp ht
    exact ht.congr (fun n => (hp n).symm)

end WP.V5.Brownian.BC.WholePrefixCoupling
