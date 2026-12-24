import Math.Probability.AlmostSureContinuousMappingMeasure
import Papers.WP.Proof.External.PointMeasureMappingClassics

/-!
# Almost surely continuous maps of convergent laws

The source probability spaces may vary with the sequence index.  The final theorem
also permits finitely many initial measures that are not probability measures and
finitely many initial random variables that are not almost everywhere measurable.
It therefore implements the exact stage-one `AlmostSureContinuousMapping` interface.
-/

noncomputable section

universe u v w z

namespace WP.Probability

open MeasureTheory Filter TopologicalSpace
open scoped _root_.Topology

/-- The continuous mapping theorem for a Borel map continuous almost everywhere for
the limiting law, with probability spaces that may vary with the sequence index. -/
theorem lawConverges_comp_of_ae_continuous
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : Type v} [TopologicalSpace F] [MetrizableSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type w} [∀ j, MeasurableSpace (Ω j)]
    {Ωlimit : Type z} [MeasurableSpace Ωlimit]
    (μ : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (X : (j : ℕ) → Ω j → E) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → E) (f : E → F)
    (hX : ∀ j, AEMeasurable (X j) (μ j)) (hZ : AEMeasurable Z Q)
    (hf : Measurable f) (hcont : ∀ᵐ ω ∂Q, ContinuousAt f (Z ω))
    (hLaw : LawConverges μ X Q Z) :
    LawConverges μ (fun j ω => f (X j ω)) Q (fun ω => f (Z ω)) := by
  have hdist := (lawConverges_iff_tendstoInDistribution μ X Q Z hX hZ).mp hLaw
  have hcont' : ∀ᵐ x ∂Q.map Z, ContinuousAt f x :=
    (ae_map_iff hZ (IsGδ.setOfPred_continuousAt f).measurableSet).mpr hcont
  apply (lawConverges_iff_tendstoInDistribution μ (fun j ω => f (X j ω))
    Q (fun ω => f (Z ω))
    (fun j => hf.comp_aemeasurable (hX j)) (hf.comp_aemeasurable hZ)).mpr
  refine ⟨fun j => hf.comp_aemeasurable (hX j), hf.comp_aemeasurable hZ, ?_⟩
  have hseq (j : ℕ) : ProbabilityMeasure.map
      (⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure E) f =
      (⟨(μ j).map (fun ω => f (X j ω)), inferInstance⟩ : ProbabilityMeasure F) := by
    apply Subtype.ext
    exact AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX j)
  have hlim : ProbabilityMeasure.map (⟨Q.map Z, inferInstance⟩ : ProbabilityMeasure E) f =
      (⟨Q.map (fun ω => f (Z ω)), inferInstance⟩ : ProbabilityMeasure F) := by
    apply Subtype.ext
    exact AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hZ
  simpa only [hseq, hlim] using
    probabilityMeasure_tendsto_map_of_ae_continuous hdist.tendsto hf hcont'

/-- The continuous mapping theorem only needs the sequence to consist of measurable
random variables on probability spaces eventually. -/
theorem lawConverges_comp_of_eventually_ae_continuous
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : Type v} [TopologicalSpace F] [MetrizableSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type w} [∀ j, MeasurableSpace (Ω j)]
    {Ωlimit : Type z} [MeasurableSpace Ωlimit]
    (μ : (j : ℕ) → Measure (Ω j)) (X : (j : ℕ) → Ω j → E)
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q] (Z : Ωlimit → E) (f : E → F)
    (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    (hX : ∀ᶠ j in atTop, AEMeasurable (X j) (μ j))
    (hZ : AEMeasurable Z Q) (hf : Measurable f)
    (hcont : ∀ᵐ ω ∂Q, ContinuousAt f (Z ω))
    (hLaw : LawConverges μ X Q Z) :
    LawConverges μ (fun j ω => f (X j ω)) Q (fun ω => f (Z ω)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.and hX)
  let μtail : (j : ℕ) → Measure (Ω (j + N)) := fun j => μ (j + N)
  let Xtail : (j : ℕ) → Ω (j + N) → E := fun j => X (j + N)
  let (j : ℕ) : IsProbabilityMeasure (μtail j) := (hN (j + N) (Nat.le_add_left N j)).1
  have hXtail (j : ℕ) : AEMeasurable (Xtail j) (μtail j) :=
    (hN (j + N) (Nat.le_add_left N j)).2
  have hLawtail : LawConverges μtail Xtail Q Z := fun g =>
    (tendsto_add_atTop_iff_nat N).mpr (hLaw g)
  have htail := lawConverges_comp_of_ae_continuous μtail Xtail Q Z f
    hXtail hZ hf hcont hLawtail
  exact fun g => (tendsto_add_atTop_iff_nat N).mp (htail g)

/-- A proof of the original generic interface, without extra mathematical assumptions. -/
theorem almostSureContinuousMapping : WP.External.AlmostSureContinuousMapping.{u, v, w, z} := by
  intro E _ _ _ _ _ F _ _ _ _ _ Ω _ Ωlimit _ μ X Q _ Z f hμ hX hZ hf hcont hLaw
  exact lawConverges_comp_of_eventually_ae_continuous μ X Q Z f hμ hX hZ hf hcont hLaw

end WP.Probability
