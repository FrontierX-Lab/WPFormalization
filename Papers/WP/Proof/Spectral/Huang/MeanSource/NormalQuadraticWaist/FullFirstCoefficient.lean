import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.Identification
import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.FirstOrderCarrierBinomial
import Papers.WP.Proof.Spectral.Huang.CarrierQuadraticSelector.CarrierBinomialSecondDifference
import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.SimpleFirstQuadratic
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleOrbitalError

/-! The actual simple and nonsimple first coefficients have a common quadratic cusp dependence. -/

noncomputable section
open MeasureTheory Set Finset
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof
open WP.V5.Spectral.GeneralLeadingVolumeProof WP.V5.Spectral.CarrierQuadraticSelectorProof
open WP.V5.Spectral.RecordsProof
open WP.V5.Spectral.SeparatingFirstProof WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

private lemma choose_fixed_type_interpolation (n a : ℕ) (ha : a ≤ 2) :
    (Nat.choose n a : ℝ) = (Nat.choose 0 a : ℝ) +
      (n : ℝ) * ((Nat.choose 1 a : ℝ) - (Nat.choose 0 a : ℝ)) +
      (Nat.choose n 2 : ℝ) * ((Nat.choose 2 a : ℝ) -
        2 * (Nat.choose 1 a : ℝ) + (Nat.choose 0 a : ℝ)) := by
  interval_cases a <;> simp [Nat.choose_one_right] <;> ring <;> simp

private lemma actual_carrier_first_interpolation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (h a k : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k))
    (n R : ℕ) (f : ℝ → ℝ) (T : ℝ) :
    let C := fun m => actualCarrierCoefficient G A h a k hs m R 1 f T
    C n = C 0 + (n : ℝ) * (C 1 - C 0) +
      (Nat.choose n 2 : ℝ) * (C 2 - 2 * C 1 + C 0) := by
  dsimp only
  by_cases ha : a ≤ 2
  · rw [first_order_carrier_coefficient_binomial G A h a k hs n R f T,
      first_order_carrier_coefficient_binomial G A h a k hs 0 R f T,
      first_order_carrier_coefficient_binomial G A h a k hs 1 R f T,
      first_order_carrier_coefficient_binomial G A h a k hs 2 R f T,
      choose_fixed_type_interpolation n a ha]
    ring
  · have hz (m : ℕ) : actualCarrierCoefficient G A h a k hs m R 1 f T = 0 :=
      carrier_coefficient_below_complexity G A h a k hs m R 1 f T (by
        unfold carrierComplexity
        omega)
    simp only [hz, sub_zero, mul_zero, zero_add, zero_sub, neg_zero]

private lemma actual_nonsimple_first_interpolation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (n R : ℕ) (f : ℝ → ℝ) (T : ℝ) :
    let C := fun m => actualNonsimpleCoefficient G A m R 1 f T
    C n = C 0 + (n : ℝ) * (C 1 - C 0) +
      (Nat.choose n 2 : ℝ) * (C 2 - 2 * C 1 + C 0) := by
  classical
  dsimp only
  unfold actualNonsimpleCoefficient
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  exact actual_carrier_first_interpolation G A q.val.1 q.val.2.1 q.val.2.2 q.property.1 q.property.2.1 n R f T

private lemma actual_simple_first_interpolation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n R : ℕ) (hR : 1 ≤ R) (f : ℝ → ℝ) (T B : ℝ)
    (hf : HuangTest f T B) :
    let C := fun m => actualSimpleCoefficient G m R 1 f
    C n = C 0 + (n : ℝ) * (C 1 - C 0) +
      (Nat.choose n 2 : ℝ) * (C 2 - 2 * C 1 + C 0) := by
  dsimp only
  let U := simpleVolumeCoefficient G 0 R 1
  let V := simpleVolumeCoefficient G 1 R 1
  let W := simpleVolumeCoefficient G 2 R 1
  let m : ℝ := Nat.choose n 2
  let a := 1 - (n : ℝ) + m
  let b := (n : ℝ) - 2 * m
  let K := fun x => a * U x + b * V x
  have heq (x : ℝ) (hx : 0 < x) : simpleVolumeCoefficient G n R 1 x = K x + m * W x := by
    have hh := simple_first_quadratic G n R hR x hx.le
    have h₂ := simple_first_second_difference G R hR x hx.le
    change simpleVolumeCoefficient G n R 1 x =
      U x + (n : ℝ) * (V x - U x) + m * boundaryFactor 0 x / (4 * Real.pi ^ 2) at hh
    rw [mul_div_assoc, ← h₂] at hh
    rw [hh]
    dsimp [K, a, b, U, V, W]
    ring
  have hcut := hf.2.2.2.2.2
  have hU : IntegrableOn (repetitionSeries f (fun x => a * U x)) (Ioi 0) volume := by
    change IntegrableOn (fun ell => repetitionSeries f (fun x => a * U x) ell) (Ioi 0) volume
    simp_rw [repetition_series_const_mul]
    exact (actual_simple_coefficient_integrable P G 0 R 1 (by decide) f T B hf).const_mul a
  have hV : IntegrableOn (repetitionSeries f (fun x => b * V x)) (Ioi 0) volume := by
    change IntegrableOn (fun ell => repetitionSeries f (fun x => b * V x) ell) (Ioi 0) volume
    simp_rw [repetition_series_const_mul]
    exact (actual_simple_coefficient_integrable P G 1 R 1 (by decide) f T B hf).const_mul b
  have hW : IntegrableOn (repetitionSeries f (fun x => m * W x)) (Ioi 0) volume := by
    change IntegrableOn (fun ell => repetitionSeries f (fun x => m * W x) ell) (Ioi 0) volume
    simp_rw [repetition_series_const_mul]
    exact (actual_simple_coefficient_integrable P G 2 R 1 (by decide) f T B hf).const_mul m
  have hK : IntegrableOn (repetitionSeries f K) (Ioi 0) volume := by
    apply (hU.add hV).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ell hell
    exact (repetition_series_add f T hcut _ _ ell hell).symm
  change repetitionIntegral f (simpleVolumeCoefficient G n R 1) =
    repetitionIntegral f U + (n : ℝ) * (repetitionIntegral f V - repetitionIntegral f U) +
      m * (repetitionIntegral f W - 2 * repetitionIntegral f V + repetitionIntegral f U)
  rw [repetition_integral_congr f _ _ heq, repetition_integral_add f T hcut _ _ hK hW]
  unfold K
  rw [repetition_integral_add f T hcut _ _ hU hV]
  simp only [repetition_integral_const_mul]
  dsimp [a, b]
  ring

/-- Every integer cusp count is determined by the three initial values of the
same geometric expectation coefficient. -/
theorem actual_first_coefficient_interpolation {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (n : ℕ) (f : HuangTestSpace) :
    let C := fun m => huangCanonicalCoefficients G H A 1 m f
    C n = C 0 + (n : ℝ) * (C 1 - C 0) +
      (Nat.choose n 2 : ℝ) * (C 2 - 2 * C 1 + C 0) := by
  let T := testCutoff f
  let A₀ := testAmplitude f
  have hf : HuangTest f T A₀ := test_valid f
  have he (m : ℕ) := NormalBorderedRetained.actual_finite_coefficient_eq_canonical
    G H A B W D m 1 1 f T A₀ le_rfl le_rfl hf
  dsimp only
  rw [← he n, ← he 0, ← he 1, ← he 2]
  unfold actualFiniteOrbitalCoefficient
  have hs := actual_simple_first_interpolation G n 1 le_rfl f T A₀ hf
  have hn := actual_nonsimple_first_interpolation G A n 1 f T
  dsimp only at hs hn
  rw [hs, hn]
  ring

end WP.V5.Spectral.NormalQuadraticWaist
