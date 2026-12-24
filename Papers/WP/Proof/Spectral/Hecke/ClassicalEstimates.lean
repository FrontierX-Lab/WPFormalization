import Papers.WP.Proof.Spectral.Hecke.Poincare.ActualHeckeEstimates
/-! Correctly scoped classical Hecke estimates. Continuity at width two follows
from McMullen, *Hausdorff dimension and conformal dynamics III*, Theorems 3.1
and 3.6. The formerly admitted global Lipschitz bound is false at that endpoint:
the dimension deficit has square-root order. See `issues.md`, issue 2.
The endpoint/range/monotonicity and large-width estimates retain their original
scope. This correction does not assert any WP spectral probability law. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter Real WP.V5.Spectral.HeckePoincareProof
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
/-- The exponent assertions of Soares used here. The geometric subgroup
uniformization in the full source input remains a separate unrepresented part. -/
theorem hecke_exponent_estimates :
    heckeExponent 2 = 1 ∧ StrictAntiOn heckeExponent (Ici 2) ∧
    ContinuousOn heckeExponent (Ici 2) ∧
    (∀ w : ℝ, 2 < w → 1 / 2 < heckeExponent w ∧ heckeExponent w < 1) ∧
    Tendsto heckeExponent atTop (𝓝 (1 / 2)) ∧
    ∃ C W : ℝ, 0 < C ∧ 2 < W ∧ ∀ w : ℝ, W ≤ w →
      |heckeExponent w - (1 / 2 + w⁻¹)| ≤ C * w ^ (-2 : ℤ) * log w := by
  exact ⟨heckeExponent_two_eq_one,
    actual_heckeExponent_strictAntiOn,
    actual_heckeExponent_continuousOn,
    fun w hw => ⟨hecke_exponent_gt_half hw.le,
      hecke_exponent_lt_one hw⟩,
    actual_heckeExponent_tendsto_half,
    actual_heckeExponent_large_width⟩

#print axioms hecke_exponent_estimates

end WP.V5.Task2.CriticalMoving
