import Papers.WP.Proof.Spectral.ActualMovingTests.BoundedTest
import Papers.WP.Proof.Spectral.Chebyshev.Definitions
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierProperties

/-- Actual zeroth-order instance of eq:edge-test-norm, with the literal
original C^0 sSup and original c in(0,1]. No higher derivative assertion. -/
lemma coreXi_compactDerivativeNorm_zero (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) :
    ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1,
      compactDerivativeNorm b.endpoint 0 (coreXi b φ c) ≤ M := by
  obtain ⟨M,hM,hbound⟩ := coreXi_uniform_order_zero b φ hφ htail
  refine ⟨M,hM,?_⟩
  intro c hc
  unfold compactDerivativeNorm
  have ha : (0:ℝ)≤b.endpoint := (by norm_num : (0:ℝ)≤1).trans (endpoint_gt_one b).le
  apply csSup_le
  · exact ⟨|iteratedDeriv 0 (coreXi b φ c) 0|,0,le_rfl,0,⟨le_rfl,ha⟩,rfl⟩
  · rintro v ⟨j,hj,x,hx,rfl⟩
    have hj0 : j=0 := by omega
    subst j
    simpa only [iteratedDeriv_zero] using hbound c hc x hx

#print axioms coreXi_compactDerivativeNorm_zero
end WP.V5.Spectral.ActualMovingTests
