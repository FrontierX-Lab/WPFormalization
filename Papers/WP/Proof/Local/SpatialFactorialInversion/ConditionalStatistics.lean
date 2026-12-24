import Papers.WP.Proof.Local.SpatialFactorialInversion.SpatialExpansion
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.SamplingFamily WP.V5.MeasuredGeometry WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- ORIGINAL per-surface area-normalized factorial statistic. -/
def conditionalFactorialStatistic (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (N j : ℕ)
    (f : WindowTuple (N : ℝ) j → ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  ∫ a, extendWindowTest f a
    ∂expectedFactorialMeasure (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) (N : ℝ)) j

theorem measurable_conditionalFactorialStatistic (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (N j : ℕ)
    (f : WindowTuple (N : ℝ) j → ℝ) (hf : Measurable f) :
    Measurable (conditionalFactorialStatistic B g n hs N j f) := by
  let K : Kernel (G.Moduli g n (fun _ => 0)) (Fin j → PSL2) := {
    toFun := fun X => expectedFactorialMeasure (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) (N : ℝ)) j
    measurable' := (Measure.measurable_bind' (ExpectedProof.measurable_orderedFactorialMeasure j)).comp
      ((primitiveSamplingMeasurability B).family g n hs (N : ℝ)) }
  exact ((measurable_extendWindowTest f hf).stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem conditionalFactorialStatistic_norm_le (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (N M j : ℕ)
    (hM : ∀ Γ : SurfaceGroup, (primitiveConfigurationExact Γ (N : ℝ)).atoms.card≤M)
    (f : WindowTuple (N : ℝ) j → ℝ) (K : ℝ) (hK : 0≤K) (hf : ∀ a, ‖f a‖≤K)
    (X : G.Moduli g n (fun _ => 0)) :
    ‖conditionalFactorialStatistic B g n hs N j f X‖≤K*(M.descFactorial j : ℝ) := by
  let Γ := B.cofiniteGroup g n hs X
  let ν := surfaceConfigurationLaw Γ (N : ℝ)
  let : IsProbabilityMeasure ν := surfaceConfigurationLaw_probability Γ (N : ℝ)
  let μ := expectedFactorialMeasure ν j
  let : IsFiniteMeasure μ := ExpectedProof.expectedFactorialMeasure_finite ν M
    (surfaceConfigurationLaw_cap Γ N M hM) j
  have hm : μ.real univ≤(M.descFactorial j : ℝ) := by
    have hh := ExpectedProof.expectedFactorialMeasure_univ_le ν M
      (surfaceConfigurationLaw_cap Γ N M hM) j
    simpa only [measureReal_def,ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top (M.descFactorial j)) hh
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all μ (extendWindowTest_bound f K hK hf))).trans
      (mul_le_mul_of_nonneg_left hm hK)

/-- Measurability/Lp are actual conclusions, not a desired variance field. -/
theorem conditionalFactorialStatistic_memLp (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ≠0) (N j : ℕ)
    (f : WindowTuple (N : ℝ) j → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hbound : ∀ a, ‖f a‖≤K) (p : ℝ≥0∞) :
    MemLp (conditionalFactorialStatistic B g n hs N j f) p (wpProbability G g n) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  obtain ⟨M,hM⟩ := FactorialGroup.exists_common_actual_primitive_cap N
  exact MemLp.of_bound (measurable_conditionalFactorialStatistic B g n hs N j f hf).aestronglyMeasurable
    (K*(M.descFactorial j : ℝ))
    (ae_of_all _ (conditionalFactorialStatistic_norm_le B g n hs N M j hM f K hK hbound))

end WP.V5.Local.SpatialInversion
