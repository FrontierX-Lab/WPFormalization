import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.RawDistance

/-! Consume the previously proved OWN native DCT/RN/TV and exact-marginal
coupling on genuine actual q. No WP/finite-original-Code identification,
probability model, moment/limit field or new ordinary input is supplied. -/
noncomputable section
namespace WP.V5.Brownian.BC.RawRootDecorationTV
open Common VertexRoot StarFactor MeasureTheory Filter
open scoped Topology

theorem actual_complete_decoration_tv_tendsto :
    Tendsto completeEventTV atTop (𝓝 (0 : ℝ)) := by
  exact NativeTVApplication.nativeTailTotalVariation_tendsto.congr'
    (Eventually.of_forall (fun k => (completeEventTV_eq_old k).symm))

/-- The full family is a family of measures, with its probability and
marginals asserted in Prop. No classical-dependent probability proof is
stored in the theorem TYPE's random-variable DATA. -/
theorem actual_complete_decoration_couplings :
    ∃ Q : ℕ → Measure (CompleteWithCemetery × CompleteWithCemetery),
      (∀ k, IsProbabilityMeasure (Q k) ∧
        (Q k).map Prod.fst = finiteCompleteLaw (k+2) ∧
        (Q k).map Prod.snd = infiniteCompleteDecorationLaw.map Sum.inr ∧
        (Q k).real {p | p.1 ≠ p.2} = completeEventTV k) ∧
      Tendsto (fun k => (Q k).real {p | p.1 ≠ p.2}) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨fun k => (NativeTVApplication.nativeMarkedCoupling k).toMeasure, ?_,
    NativeTVApplication.nativeMarkedCoupling_failure_tendsto⟩
  intro k
  exact ⟨inferInstance, NativeTVApplication.nativeMarkedCoupling_first k,
    NativeTVApplication.nativeMarkedCoupling_second k,
    (NativeTVApplication.nativeMarkedCoupling_failure_eq_tv k).trans
      (completeEventTV_eq_old k).symm⟩

end WP.V5.Brownian.BC.RawRootDecorationTV
