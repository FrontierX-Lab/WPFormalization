import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualEmbeddedPointHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PolynomialMassHeat
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.PointSupport
import Papers.WP.Proof.External.ActualResidualScattering

/-! Absolute heat convergence for the entire point measure of the original finite-area operator. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The entire original finite-area point spectrum has an absolutely
convergent heat transform at every time with positive real part. -/
theorem actual_full_point_heat_integrable (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun lam : ℝ => Complex.exp (-z * (lam : ℂ)))
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) := by
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hf.lt_top⟩
  let ν := PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
  obtain ⟨C,hC,hBound⟩ := ActualOperator.exists_actual_embedded_point_mass_polynomial Γ hG
  have hSmall : ν (Ico 0 (1/4)) < ⊤ :=
    (Classical.actual_full_small_point_count Γ hG hf).trans_lt (ENNReal.natCast_lt_top _)
  let a := (ν (Ico 0 (1/4))).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hNeg : ν (Iio 0) = 0 := SignedIntegrals.actual_point_negative_zero Γ hG
  apply heat_integrable_of_polynomial_mass ν hNeg (a+C*2^12) 12 _ z hz
  intro n
  let R := (n : ℝ)+1
  have hR₁ : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR : 1/4 ≤ R := (by norm_num : (1/4 : ℝ) ≤ 1).trans hR₁
  have hCover : Icc 0 R ⊆ Ico 0 (1/4) ∪ Icc (1/4) R := by
    intro x hx
    rcases lt_or_ge x (1/4) with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  have hRU : R+1 ≤ 2*R := by linarith only [hR₁]
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ R+1) hRU 12
  have hRpow : 1 ≤ R^12 := one_le_pow₀ hR₁
  calc
    _ ≤ ν (Ico 0 (1/4)) + ν (Icc (1/4) R) :=
      (measure_mono hCover).trans (measure_union_le _ _)
    _ ≤ ν (Ico 0 (1/4)) + ENNReal.ofReal (C*(R+1)^12) := add_le_add_right (hBound R hR) _
    _ = ENNReal.ofReal (a+C*(R+1)^12) := by
      rw [ENNReal.ofReal_add ha (by positivity)]
      rw [ENNReal.ofReal_toReal hSmall.ne]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow] at hPow
      have hAB := mul_le_mul_of_nonneg_left hRpow ha
      have hCD := mul_le_mul_of_nonneg_left hPow hC
      change a+C*(R+1)^12 ≤ (a+C*2^12)*R^12
      linarith only [hAB,hCD]

end WP.V5.Stage1.RegularizedHeat
