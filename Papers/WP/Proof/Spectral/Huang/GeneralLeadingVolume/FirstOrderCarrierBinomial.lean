import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.FirstOrderKernelBinomial
import Papers.WP.Proof.Spectral.Huang.RecordSource.CarrierCoefficientVanishing

noncomputable section
universe u v w
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.RecordsProof
  Finset MeasureTheory

/-- The native physical edge integral preserves the exact cusp-label factor.
Nonpositive edge vectors are handled by their literal zero filling fibre. -/
theorem first_order_pattern_coefficient_binomial {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(n R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualPatternCoefficient G A h a k hs p n R 1 f T=
      (Nat.choose n a:ℝ)*actualPatternCoefficient G A h a k hs p a R 1 f T := by
  have hst:3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  unfold actualPatternCoefficient
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    by_cases hy:∀e,0<y e
    · rw [first_order_full_kernel_binomial G p h a R hst n (p.slotLengths y)
        (fun i=>(p.slotLengths_positive y hy i).le)]
      ring
    · rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy]
      ring

/-- The ENTIRE original finite pattern sum, with its original1/k! and no
symmetry/twist factor changed. This is a same-native RHS identity, not a
claim about an individually selected ambient carrier class expectation. -/
theorem first_order_carrier_coefficient_binomial {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A h a k hs n R 1 f T=
      (Nat.choose n a:ℝ)*actualCarrierCoefficient G A h a k hs a R 1 f T := by
  unfold actualCarrierCoefficient
  calc
    _ = (k.factorial:ℝ)⁻¹*∑p:CarrierPattern k,
        (Nat.choose n a:ℝ)*actualPatternCoefficient G A h a k hs p a R 1 f T := by
      congr 1
      apply sum_congr rfl
      intro p _hp
      exact first_order_pattern_coefficient_binomial G A h a k hs p n R f T
    _ = _ := by rw [←mul_sum];ring

end WP.V5.Spectral.GeneralLeadingVolumeProof
