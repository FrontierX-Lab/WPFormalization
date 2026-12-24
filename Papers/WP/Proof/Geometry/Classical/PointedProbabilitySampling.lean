import Papers.WP.Proof.Geometry.PointedSamplingRandom
import Papers.WP.Proof.Geometry.Sampling.Convergence

/-! Rooted probability reconstruction on the original complete separable spaces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace WP.V5.MeasuredGeometry.ClassicalProposal

/-- The original LVW n=0, mass-one target. Its four
clauses preserve the existing native statements and contain no paper bound. -/
def PointedProbabilitySamplingTarget : Prop :=
  (∀ X Y : PolishPointedProbability,
    (∀ k, finiteSampleLaw X k = finiteSampleLaw Y k) →
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
  (∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : Ω → PolishPointedProbability) (Y : Ω' → PolishPointedProbability),
    AEMeasurable (fun ω => toPointedProbabilityClass (X ω)) P →
    AEMeasurable (fun ω => toPointedProbabilityClass (Y ω)) Q →
    (∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
      (∫ ω, ∫ m, f m ∂finiteSampleLaw (X ω) k ∂P) =
        ∫ ω, ∫ m, f m ∂finiteSampleLaw (Y ω) k ∂Q) →
    P.map (fun ω => toPointedProbabilityClass (X ω)) =
      Q.map (fun ω => toPointedProbabilityClass (Y ω))) ∧
  (∀ (Xn : ℕ → PolishPointedProbability) (X : PolishPointedProbability),
    Tendsto (fun n => compactGP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0) ↔
    ∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
      Tendsto (fun n => ∫ m, f m ∂finiteSampleLaw (Xn n) k)
        atTop (𝓝 (∫ m, f m ∂finiteSampleLaw X k))) ∧
  PolishSpace PointedProbabilityClass

end WP.V5.MeasuredGeometry.ClassicalProposal

/-! Root approved ONE exact derived ordinary LVW n=0, mass-one scope:
_out/v5-stage1/reviews/pointed-probability-published/approval.json
SHA19d1cbe7084eb978ce8283c8f56f62494428f66050f416842735006068f111f4.
Published Section2.1 pp1344–1346, Eq2.5/2.8/2.14 and Proposition2.6.
The original root may be outside support. Full actual sample laws, raw SUM cost,
quotient and topology are retained. No paper radial or Brownian claim is assumed.
-/
namespace WP.V5.MeasuredGeometry.Classical
/-- ONE approved ordinary input, with the exact unchanged four-clause target. -/
theorem rooted_probability_sampling :
    ClassicalProposal.PointedProbabilitySamplingTarget := by
  exact ⟨Sampling.deterministic, Sampling.random_reconstruction, Sampling.gp_and_weak,
    Sampling.pointed_probability_polish⟩
end WP.V5.MeasuredGeometry.Classical
