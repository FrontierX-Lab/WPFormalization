import Papers.WP.Proof.Geometry.PointedProbabilityDefinitions
import Papers.WP.Proof.Geometry.Classical.PointedProbabilitySampling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Genuine finite sampled distance laws and the classical deterministic/random
reconstruction statements. No Brownian volume identification is assumed. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace WP.V5.MeasuredGeometry

/-- Matrix observations are genuinely measurable and probability-valued. -/
theorem finiteSampleMatrix_measurable (X : PolishPointedProbability) (k : ℕ) :
    Measurable (finiteSampleMatrix X k) := by
  apply Measurable.of_eval
  intro p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp only [finiteSampleMatrix, Option.elim_none, Option.elim_some]
  all_goals fun_prop

theorem finiteSampleLaw_probability (X : PolishPointedProbability) (k : ℕ) :
    IsProbabilityMeasure (finiteSampleLaw X k) := by
  unfold finiteSampleLaw
  infer_instance

/-- Classical pointed reconstruction on complete separable probability spaces.
The finite laws include every root-to-sample distance and every sample pair. -/
theorem sampled_pointed_reconstruction (X Y : PolishPointedProbability)
    (h : ∀ k, finiteSampleLaw X k = finiteSampleLaw Y k) :
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  exact Classical.rooted_probability_sampling.{0, 0}.1 X Y h

/-- The distributional reconstruction step is explicit: deterministic space
reconstruction alone does not identify distributions of random spaces. -/
theorem random_sampled_pointed_reconstruction
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : Ω → PolishPointedProbability) (Y : Ω' → PolishPointedProbability)
    (hX : AEMeasurable (fun ω => toPointedProbabilityClass (X ω)) P)
    (hY : AEMeasurable (fun ω => toPointedProbabilityClass (Y ω)) Q)
    (h : ∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
      (∫ ω, ∫ m, f m ∂finiteSampleLaw (X ω) k ∂P) =
        ∫ ω, ∫ m, f m ∂finiteSampleLaw (Y ω) k ∂Q) :
    P.map (fun ω => toPointedProbabilityClass (X ω)) =
      Q.map (fun ω => toPointedProbabilityClass (Y ω)) := by
  exact Classical.rooted_probability_sampling.2.1 P Q X Y hX hY h

/-- GPW's sampled-law topology, with ALW's additional marked-root coordinates.
Weak convergence is stated using genuine bounded continuous matrix tests. -/
theorem pointedGP_iff_sampled_weak (Xn : ℕ → PolishPointedProbability)
    (X : PolishPointedProbability) :
    Tendsto (fun n => compactGP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0) ↔
    ∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
      Tendsto (fun n => ∫ m, f m ∂finiteSampleLaw (Xn n) k)
        atTop (𝓝 (∫ m, f m ∂finiteSampleLaw X k)) := by
  exact Classical.rooted_probability_sampling.{0, 0}.2.2.1 Xn X

theorem pointedProbabilityClass_polish : PolishSpace PointedProbabilityClass := by
  exact Classical.rooted_probability_sampling.{0, 0}.2.2.2

end WP.V5.MeasuredGeometry
