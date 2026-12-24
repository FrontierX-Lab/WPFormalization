import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Borel

/-! Exact-marginal coupling of the actual native root decorations. The sole
coupling existence input is the canonical independent maximal-coupling theorem
on the standard Borel carrier proved in Borel.lean. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution WP.V5.Brownian.BC.RootNormalizer

/-- A selected maximal coupling of the genuine laws at physical size k+2.
This is a consequence of the independent classical coupling theorem, not an
arbitrary law or a field in a paper-specific source interface. -/
def markedCoupling [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (k : ℕ) : ProbabilityMeasure (CompleteWithCemetery × CompleteWithCemetery) :=
  Classical.choose (WP.V5.Brownian.Classical.maximal_coupling
    (finiteProbability ht (k+2) (by omega)) (limitingProbability ht hm))

theorem markedCoupling_first [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (k : ℕ) :
    (markedCoupling ht hm k).toMeasure.map Prod.fst = finiteCompleteLaw (k+2) :=
  (Classical.choose_spec (WP.V5.Brownian.Classical.maximal_coupling
    (finiteProbability ht (k+2) (by omega)) (limitingProbability ht hm))).1

theorem markedCoupling_second [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (k : ℕ) :
    (markedCoupling ht hm k).toMeasure.map Prod.snd =
      infiniteCompleteDecorationLaw.map Sum.inr :=
  (Classical.choose_spec (WP.V5.Brownian.Classical.maximal_coupling
    (finiteProbability ht (k+2) (by omega)) (limitingProbability ht hm))).2.1

theorem markedCoupling_failure_eq_tv [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (k : ℕ) :
    (markedCoupling ht hm k).toMeasure.real {p | p.1 ≠ p.2} = tailTotalVariation ht hm k :=
  (Classical.choose_spec (WP.V5.Brownian.Classical.maximal_coupling
    (finiteProbability ht (k+2) (by omega)) (limitingProbability ht hm))).2.2

theorem markedCoupling_failure_le [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (k : ℕ) :
    (markedCoupling ht hm k).toMeasure.real {p | p.1 ≠ p.2} ≤ commonMassDeficit (k+2) := by
  rw [markedCoupling_failure_eq_tv]
  exact (actual_totalVariation_bound ht hm (k+2) (by omega)).2

theorem markedCoupling_failure_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto (fun k => (markedCoupling ht hm k).toMeasure.real {p | p.1 ≠ p.2}) atTop (𝓝 (0:ℝ)) := by
  simpa only [markedCoupling_failure_eq_tv] using tailTotalVariation_tendsto ht hm c hc hReg C hC hF

end WP.V5.Brownian.BC.RootTV
