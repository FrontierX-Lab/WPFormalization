import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.RootDisintegration
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.UniquePortEvents

/-! Identification with the actual finite forest and its complete-code image.
This is an exact finite-measure computation, not a separate model limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem allPortsLiveLaw_eq_finite_event (n : ℕ) (A : Set CompleteDecoration)
    (hA : MeasurableSet A) :
    allPortsLiveLaw n A = finiteForestLaw
      {d | forestLeafCount d = n ∧
        completeCode n d ∈ (Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A} := by
  have hE : MeasurableSet {d : FiniteForestSeed | forestLeafCount d = n ∧
      completeCode n d ∈ (Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A} :=
    (measurableSet_forestSize n).inter
      ((measurableSet_inr_image A hA).preimage (measurable_completeCode n))
  rw [allPortsLiveLaw,Measure.bind_apply hA (measurable_livePortKernel n).aemeasurable,
    finiteForestLaw,Measure.bind_apply hE measurable_attachOrdinaryChildren.aemeasurable]
  apply lintegral_congr
  intro d
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachLivePorts,Measure.sum_apply _ hA,attachOrdinaryChildren,Measure.map_apply hm hE]
  exact (localPortTest_measure n d A hA).symm

theorem finiteCompleteLaw_live (n : ℕ) (A : Set CompleteDecoration) (hA : MeasurableSet A) :
    finiteCompleteLaw n ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A) =
      ((rootNormalizer n)⁻¹ • allPortsLiveLaw n) A := by
  have hI := measurableSet_inr_image A hA
  rw [finiteCompleteLaw,Measure.map_apply (measurable_completeCode n) hI,
    finiteConditionedForestLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hI.preimage (measurable_completeCode n)),
    Measure.smul_apply,smul_eq_mul,allPortsLiveLaw_eq_finite_event n A hA]
  congr 1
  congr 1
  ext d
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,and_comm]

theorem finiteCompleteLaw_live_RN (n : ℕ) (hE0 : expectedChildren ≠ 0)
    (hEtop : expectedChildren ≠ ∞) (A : Set CompleteDecoration) (hA : MeasurableSet A) :
    finiteCompleteLaw n ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A) =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)) A := by
  rw [finiteCompleteLaw_live n A hA,normalizedLiveLaw_eq_RN n hE0 hEtop]

end WP.V5.Brownian.BC.StarFactor
