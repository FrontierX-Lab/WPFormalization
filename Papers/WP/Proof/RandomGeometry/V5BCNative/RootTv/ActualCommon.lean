import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.CommonBound

/-! A genuine common submeasure of the actual finite and infinite native
complete-decoration/cemetery probability laws. Continuous marks retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution WP.V5.Brownian.BC.RootNormalizer

def commonMeasure (n : ℕ) : Measure CompleteWithCemetery :=
  (infiniteCompleteDecorationLaw.withDensity (capDensity n)).map Sum.inr

/-- Only valid physical sizes n>=2 are turned into probabilities. -/
def finiteProbability [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (n : ℕ) (hn : 2≤n) : ProbabilityMeasure CompleteWithCemetery :=
  ⟨finiteCompleteLaw n,NativeQ.finiteCompleteLaw_probability_of_finite n hn ht⟩

def limitingProbability [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) : ProbabilityMeasure CompleteWithCemetery :=
  letI := NativeQ.infiniteCompleteLaw_probability_of_finite ht (expectedChildren_ne_top_of_fivehalves hm)
  ⟨infiniteCompleteDecorationLaw.map Sum.inr,by infer_instance⟩

theorem commonMeasure_mass (n : ℕ) : commonMeasure n univ = capMass n := by
  rw [commonMeasure,Measure.map_apply measurable_inr MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

theorem commonMeasure_le_infinite (n : ℕ) :
    commonMeasure n ≤ infiniteCompleteDecorationLaw.map Sum.inr := by
  have h : infiniteCompleteDecorationLaw.withDensity (capDensity n) ≤
      infiniteCompleteDecorationLaw.withDensity (fun _ => 1) :=
    withDensity_mono (Eventually.of_forall (capDensity_le_one n))
  change infiniteCompleteDecorationLaw.withDensity (capDensity n) ≤
    infiniteCompleteDecorationLaw.withDensity (1 : CompleteDecoration → ℝ≥0∞) at h
  rw [withDensity_one] at h
  exact Measure.map_mono h measurable_inr

theorem commonMeasure_le_finite [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (n : ℕ) :
    commonMeasure n ≤ finiteCompleteLaw n := by
  have h : infiniteCompleteDecorationLaw.withDensity (capDensity n) ≤
      infiniteCompleteDecorationLaw.withDensity (rootLikelihood n) :=
    withDensity_mono (Eventually.of_forall (fun d => min_le_left (rootLikelihood n d) 1))
  rw [NativeQ.full_root_RN_of_finite n ht (expectedChildren_ne_top_of_fivehalves hm)]
  exact (Measure.map_mono h measurable_inr).trans (Measure.le_add_right le_rfl)

theorem actual_totalVariation_bound [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (n : ℕ) (hn : 2≤n) :
    0 ≤ WP.V5.Brownian.Classical.totalVariationDistance (finiteProbability ht n hn) (limitingProbability ht hm) ∧
      WP.V5.Brownian.Classical.totalVariationDistance (finiteProbability ht n hn) (limitingProbability ht hm) ≤
        commonMassDeficit n := by
  have h := totalVariation_bounds_common (finiteProbability ht n hn) (limitingProbability ht hm)
    (commonMeasure n) (commonMeasure_le_finite ht hm n) (commonMeasure_le_infinite n)
  simpa only [measureReal_def,commonMeasure_mass,commonMassDeficit] using h

end WP.V5.Brownian.BC.RootTV
