import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.ActualCommon

/-! Own native complete-decoration TOTAL VARIATION convergence, in the
existing sup-events convention, including actual cemetery and all marks.
The physical-size restriction n>=2 is explicit, with no invented fallback law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution WP.V5.Brownian.BC.RootNormalizer

theorem actual_totalVariation_eventual [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))))
    (delta : ℝ) (hdelta : 0<delta) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2≤n,
      WP.V5.Brownian.Classical.totalVariationDistance (finiteProbability ht n hn) (limitingProbability ht hm) < delta := by
  have h := (commonMassDeficit_tendsto ht hm c hc hReg C hC hF).eventually (eventually_lt_nhds hdelta)
  filter_upwards [h] with n hn
  intro hn2
  exact (actual_totalVariation_bound ht hm n hn2).2.trans_lt hn

/-- Explicit valid-size tail: index k represents the physical size n=k+2. -/
def tailTotalVariation [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (k : ℕ) : ℝ :=
  WP.V5.Brownian.Classical.totalVariationDistance
    (finiteProbability ht (k+2) (by omega)) (limitingProbability ht hm)

theorem tailTotalVariation_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto (tailTotalVariation ht hm) atTop (𝓝 (0:ℝ)) := by
  have hLoss := (commonMassDeficit_tendsto ht hm c hc hReg C hC hF).comp (tendsto_add_atTop_nat 2)
  exact squeeze_zero
    (fun k => (actual_totalVariation_bound ht hm (k+2) (by omega)).1)
    (fun k => (actual_totalVariation_bound ht hm (k+2) (by omega)).2) hLoss

end WP.V5.Brownian.BC.RootTV
