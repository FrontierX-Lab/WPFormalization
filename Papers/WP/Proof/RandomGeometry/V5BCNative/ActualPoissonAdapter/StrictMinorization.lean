import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity

/-! OWN strict-epsilon adapter to the already proved ALL-angle actual
minorization. The endpoint theta0=0 and arbitrary closeness to pi are retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ActualPoissonAdapter
open SpineKernel

theorem actual_strict_angle_minorization :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∀ θ : SpineType,
      ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ := by
  obtain ⟨ε,hε,hε1,hminor⟩ := actualSpineKernel_doeblin
  refine ⟨ε/2,by positivity,by linarith,?_⟩
  intro θ
  apply le_trans ?_ (hminor θ)
  apply Measure.le_iff.mpr
  intro A _hA
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : ε/2≤ε)) zero_le

end WP.V5.Brownian.BC.ActualPoissonAdapter
