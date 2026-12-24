import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.QuadraticKernelCoefficient
import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeUniform

noncomputable section
universe u v w
namespace WP.V5.Spectral.QuadraticCarrierProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Finset MeasureTheory

/-- Actual finite coefficient integrals inherit the exact binomial label.
Outside the positive edge cone the SAME intrinsic fibre is literally zero;
inside it the actual kernel identity applies. No per-class expectation is
inferred from the total orbital formula. -/
theorem quadratic_pattern_coefficient_polynomial {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P){H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)(hs:Stable 0 (2+1))(p:CarrierPattern 1)
    (n R:ℕ)(hR:1 ≤ R)(f:ℝ→ℝ)(T:ℝ) :
    actualPatternCoefficient G A 0 2 1 hs p n R 1 f T=
      (Nat.choose n 2:ℝ)*actualPatternCoefficient G A 0 2 1 hs p 2 1 1 f T := by
  unfold actualPatternCoefficient
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy:∀e,0 < y e
  · have hx : 0 < (p.slotLengths y) 0 := hy (p.edgeOfSlot 0)
    rw [quadratic_kernel_polynomial G p n R hR (p.slotLengths y) hx]
    ring
  · rw [edge_fibre_zero_nonpositive A 0 2 1 hs p f T y hy]
    ring

/-- Whole literal two-cusp carrier coefficient, including the actual 1/k!
pattern normalization. Every n>=0 and every record cutoff R>=1 occur. -/
theorem quadratic_carrier_coefficient_polynomial {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P){H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)(hs:Stable 0 (2+1))
    (n R:ℕ)(hR:1 ≤ R)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A 0 2 1 hs n R 1 f T=
      (Nat.choose n 2:ℝ)*actualCarrierCoefficient G A 0 2 1 hs 2 1 1 f T := by
  unfold actualCarrierCoefficient
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro p _hp
  exact quadratic_pattern_coefficient_polynomial G A hs p n R hR f T

/-- Exact single-pattern and slot-factorial normalization of the same actual
coefficient. Primitive orientations remain inside the original fibre. -/
theorem quadratic_carrier_single_pattern {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P){H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)(hs:Stable 0 (2+1))
    (n R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A 0 2 1 hs n R 1 f T=
      actualPatternCoefficient G A 0 2 1 hs singletonPattern n R 1 f T := by
  unfold actualCarrierCoefficient
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  exact singleton_pattern_sum _

end WP.V5.Spectral.QuadraticCarrierProof
