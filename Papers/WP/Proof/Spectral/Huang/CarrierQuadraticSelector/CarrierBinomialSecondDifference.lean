import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.FirstOrderCarrierBinomial

noncomputable section
universe u v w
namespace WP.V5.Spectral.CarrierQuadraticSelectorProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.GeneralLeadingVolumeProof WP.V5.Spectral.RecordsProof

/-- The exact n=0,1,2 binomial selector, including a>2. -/
lemma choose_two_second_difference (a:ℕ) :
    (Nat.choose 2 a:ℝ)-2*(Nat.choose 1 a:ℝ)+(Nat.choose 0 a:ℝ)=
      if a=2 then 1 else 0 := by
  by_cases ha:a ≤ 2
  · interval_cases a <;> norm_num
  · have h₂:2<a := by omega
    have h₁:1<a := by omega
    have h₀:0<a := by omega
    rw [Nat.choose_eq_zero_of_lt h₂,Nat.choose_eq_zero_of_lt h₁,
      Nat.choose_eq_zero_of_lt h₀,ite_eq_right (by omega:a≠2)]
    norm_num

/-- Native coefficient difference selects its intrinsic a=2 label. No
asymptotic coefficient polynomial is assumed; the full kernel/edge/pattern
binomial theorem was proved separately from literal records. -/
theorem carrier_first_second_difference {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A h a k hs 2 R 1 f T-
      2*actualCarrierCoefficient G A h a k hs 1 R 1 f T+
        actualCarrierCoefficient G A h a k hs 0 R 1 f T=
      if a=2 then actualCarrierCoefficient G A h a k hs 2 R 1 f T else 0 := by
  calc
    _ = ((Nat.choose 2 a:ℝ)-2*(Nat.choose 1 a:ℝ)+(Nat.choose 0 a:ℝ))*
        actualCarrierCoefficient G A h a k hs a R 1 f T := by
      rw [first_order_carrier_coefficient_binomial G A h a k hs 2 R f T,
        first_order_carrier_coefficient_binomial G A h a k hs 1 R f T,
        first_order_carrier_coefficient_binomial G A h a k hs 0 R f T]
      ring
    _ = _ := by
      rw [choose_two_second_difference]
      by_cases ha:a=2
      · subst a
        rw [ite_eq_left (rfl:2=2),ite_eq_left (rfl:2=2),one_mul]
      · rw [ite_eq_right ha,ite_eq_right ha,zero_mul]

/-- Stability plus true j<complexity vanishing leaves only the original
(0,2,1) native carrier; all other stable physical types are killed. -/
theorem carrier_first_quadratic_type_selector {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hk:1 ≤ k)(hs:Stable h (a+k))(R:ℕ)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A h a k hs 2 R 1 f T-
      2*actualCarrierCoefficient G A h a k hs 1 R 1 f T+
        actualCarrierCoefficient G A h a k hs 0 R 1 f T=
      if h=0 ∧ a=2 ∧ k=1 then actualCarrierCoefficient G A h a k hs 2 R 1 f T else 0 := by
  rw [carrier_first_second_difference]
  by_cases ha:a=2
  · subst a
    rw [ite_eq_left (rfl:2=2)]
    by_cases hq:h=0 ∧ 2=2 ∧ k=1
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq]
      exact carrier_coefficient_below_complexity G A h 2 k hs 2 R 1 f T (by
        unfold carrierComplexity
        omega)
  · rw [ite_eq_right ha,ite_eq_right (by intro hq;exact ha hq.2.1)]

end WP.V5.Spectral.CarrierQuadraticSelectorProof
