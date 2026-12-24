import Papers.WP.Proof.RandomGeometry.V5BCNative.RandomLengthMinimum.Bound

/-! Whole-trajectory lower-barrier events are dominated by the actual
finite minimum events, including depth zero and every finite endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.SourceOriginEscape
open Common RandomLengthMinimum

lemma actual_full_barrier_le_finite_limsup (θ : SpineType)
    (S : ClassicalSpineSource θ) (M : ℝ) :
    S.probability {ω | ∀ k, -M≤trajectoryLabel ω.val k} ≤
      limsup (fun h : ℕ => S.probability {ω | ∀ k≤h,
        -(0 : ℝ)-2*(M/2)/Real.sqrt (h : ℝ)≤
          trajectoryLabel ω.val k/Real.sqrt (h : ℝ)}) atTop := by
  have hp (h : ℕ) : S.probability {ω | ∀ k, -M≤trajectoryLabel ω.val k} ≤
      S.probability {ω | ∀ k≤h, -(0 : ℝ)-2*(M/2)/Real.sqrt (h : ℝ)≤
          trajectoryLabel ω.val k/Real.sqrt (h : ℝ)} := by
    apply measure_mono
    intro ω hω k _
    have hd := div_le_div_of_nonneg_right (hω k) (Real.sqrt_nonneg (h : ℝ))
    have he : -(0 : ℝ)-2*(M/2)/Real.sqrt (h : ℝ)=(-M)/Real.sqrt (h : ℝ) := by ring
    rw [he]
    exact hd
  exact le_limsup_of_frequently_le (Filter.Eventually.of_forall hp).frequently

end WP.V5.Brownian.BC.SourceOriginEscape
