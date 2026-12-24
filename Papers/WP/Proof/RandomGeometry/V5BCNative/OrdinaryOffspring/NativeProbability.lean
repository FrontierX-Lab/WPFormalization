import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.OffspringExponentialMoment

/-! Transfer the ordinary black-cut weights to the actual native cut-root
law and normalize the bounded-bias area root by its finite angular mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots CutRootComparison

theorem cutRootDegreeMeasure_zero_atom : cutRootDegreeMeasure {0}=0 := by
  rw [cutRootDegreeMeasure_atom]
  have he : cutRootDegreeSet 0=∅ := by
    ext d
    simp only [cutRootDegreeSet,mem_ofPred_eq,mem_empty_iff_false,iff_false]
    intro h
    exact (Nat.ne_of_gt (blackPorts_pos d.1)) h.1
  rw [he,measure_empty]

theorem cutRootDegreeMeasure_univ_eq_weight_sum :
    cutRootDegreeMeasure univ = ∑' k : ℕ, rawOffspringWeight k := by
  calc
    cutRootDegreeMeasure univ = ∑' K : ℕ, cutRootDegreeMeasure {K} :=
      by
        calc
          _ = (Measure.sum (fun K => cutRootDegreeMeasure {K} • Measure.dirac K)) univ :=
            (congrArg (fun μ : Measure ℕ => μ univ) (Measure.sum_smul_dirac cutRootDegreeMeasure)).symm
          _ = _ := by rw [Measure.sum_apply _ MeasurableSet.univ]; simp
    _ = cutRootDegreeMeasure {0}+∑' k : ℕ, cutRootDegreeMeasure {k+1} :=
      tsum_eq_zero_add' (ENNReal.summable (f := fun k : ℕ => cutRootDegreeMeasure {k+1}))
    _ = _ := by simp only [cutRootDegreeMeasure_zero_atom,cutRootDegreeMeasure_succ_atom,zero_add]

/-- The actual cut-root measure is finite by the proved original angular
bound. Its mass need only be finite to normalize the area bias. -/
theorem cutRootMeasure_finite_from_angular_decay : cutRootMeasure univ ≠ ∞ := by
  obtain ⟨δ,hδ,hSum⟩ := original_offspring_exponential_moment
  rw [← cutRootDegreeMeasure_total,cutRootDegreeMeasure_univ_eq_weight_sum]
  apply ne_top_of_le_ne_top hSum
  apply ENNReal.tsum_le_tsum
  intro k
  have hWeight : 1 ≤ ENNReal.ofReal (Real.exp (δ * (k : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hWeight zero_le)

theorem native_rootPatchQ_probability : IsProbabilityMeasure rootPatchQ :=
  actual_native_rootPatchQ_probability cutRootMeasure_finite_from_angular_decay

theorem native_rootDecorationQ_probability : IsProbabilityMeasure rootDecorationQ :=
  actual_native_rootDecorationQ_probability cutRootMeasure_finite_from_angular_decay

end WP.V5.Brownian.BC.OrdinaryOffspring
