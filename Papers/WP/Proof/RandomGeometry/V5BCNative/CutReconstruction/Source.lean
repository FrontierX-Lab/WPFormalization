import Papers.WP.Proof.RandomGeometry.V5BCNative.CutReconstruction.Join

/-! Exact recovery of the original raw decorated tree law, not only an
angle marginal or a free geometric image. All discarded branches remain. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutReconstruction
open Common RootCone SourceTail FixedCutProduct MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

def fibreLaw (S : SourceFamily) (h : ℕ) (θ : SpineType) : Measure (PrefixData (h+1) × Trajectory) :=
  (earliestPrefixMeasure h θ).prod (sourceTrajectoryLaw halfType (S halfType))

/-- Gluing the actual cut-parent prefix and independent ordinary π/2 child
recovers the SAME original source restricted to its earliest cut at h. -/
theorem fibre_join_eq_source_restriction (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    (fibreLaw S h θ).map (fun q => join (h+1) q.1 q.2)=
      (sourceTrajectoryLaw θ T).restrict (earliestCutEvent h) := by
  rw [fibreLaw,←source_earliest_cut_product S h θ T,
    Measure.map_map (measurable_join (h+1)) (measurable_splitAt (h+1))]
  have he : (fun q : PrefixData (h+1) × Trajectory => join (h+1) q.1 q.2) ∘ splitAt (h+1)=id := by
    funext ω
    exact join_split (h+1) ω
  rw [he,Measure.map_id]

/-- True countable law reconstruction of the whole original source.
The only Source parameter has the unchanged original three fields. -/
theorem source_eq_sum_independent_gluings (S : SourceFamily) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    sourceTrajectoryLaw θ T = Measure.sum (fun h =>
      (fibreLaw S h θ).map (fun q => join (h+1) q.1 q.2)) := by
  simp_rw [fibre_join_eq_source_restriction S _ θ T]
  exact source_eq_sum_earliest_restrictions θ T

end WP.V5.Brownian.BC.CutReconstruction
