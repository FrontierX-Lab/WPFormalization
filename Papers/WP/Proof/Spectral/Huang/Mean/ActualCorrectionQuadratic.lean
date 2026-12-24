import Papers.WP.Proof.Spectral.Huang.Classical.HuangFirstCorrectionClassical
import Mathlib.Data.Nat.Choose.Cast

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof

lemma firstCorrection_eq_original {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (n : ℕ) (f : HuangTestSpace) :
    firstCorrection G H A n f = originalCoefficients G H A 1 n f :=
  actualLimitCoefficients_eq_of_original G H A _ _ n
    (originalExpansionConstant_spec G H A).2 1 le_rfl f

/-- Exact binomial-basis decomposition of the SAME independently defined κ.
The actual W_i are the explicit three-value interpolation expressions. -/
theorem actual_first_correction_quadratic {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (n : ℕ) (f : HuangTestSpace) :
    firstCorrection G H A n f = correctionW0 G H A f + (n : ℝ) * correctionW1 G H A f +
      (Nat.choose n 2 : ℝ) * correctionW2 G H A f := by
  obtain ⟨x,y,z,h⟩ := original_first_correction_quadratic G H A f
  simp only [correctionW0,correctionW1,correctionW2,firstCorrection_eq_original]
  rw [h n,h 1,h 2,h 3]
  norm_num
  ring

lemma correctionW0_eq_zero_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (f : HuangTestSpace) :
    correctionW0 G H A f = firstCorrection G H A 0 f := by
  simpa using (actual_first_correction_quadratic G H A 0 f).symm

lemma correctionW1_eq_first_difference {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (f : HuangTestSpace) :
    correctionW1 G H A f = firstCorrection G H A 1 f - firstCorrection G H A 0 f := by
  have h := actual_first_correction_quadratic G H A 1 f
  simp only [Nat.cast_one,Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2),Nat.cast_zero,
    one_mul,zero_mul,add_zero] at h
  rw [← correctionW0_eq_zero_cusps G H A f]
  linarith

/-- The highest ordinary n-power has coefficient W2/2; no missing orientation
or binomial factor is absorbed into a selected exceptional measure. -/
theorem actual_first_correction_power_basis {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (n : ℕ) (f : HuangTestSpace) :
    firstCorrection G H A n f = correctionW0 G H A f +
      (n : ℝ) * (correctionW1 G H A f - correctionW2 G H A f / 2) +
      (n : ℝ)^2 / 2 * correctionW2 G H A f := by
  rw [actual_first_correction_quadratic G H A n f,Nat.cast_choose_two]
  ring

lemma actual_second_difference {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (n : ℕ) (f : HuangTestSpace) :
    firstCorrection G H A (n+2) f - 2 * firstCorrection G H A (n+1) f +
      firstCorrection G H A n f = correctionW2 G H A f := by
  rw [actual_first_correction_power_basis G H A (n+2) f,
    actual_first_correction_power_basis G H A (n+1) f,
    actual_first_correction_power_basis G H A n f]
  push_cast
  ring

end WP.V5.Spectral.CriticalMeanProof
