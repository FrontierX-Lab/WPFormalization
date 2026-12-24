import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockGaussian
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianProjectionAlgebra
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Orthogonal decomposition of the original multiblock Gaussian increments. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)
private abbrev Q (x : Endpoint) := actualBCMarkedProjectionVariance (x 0, x 1)

/-- The Gaussian total of the initial original blocks and the terminal block. -/
def actualMarkedBridgeGaussianTotal {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r × Endpoint) : Endpoint :=
  (∑ j, w j • X.1 j) + s • X.2

/-- Remove the original terminal direction from all the prefix block increments. -/
def actualMarkedBridgeGaussianResidual {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r × Endpoint) : Blocks r :=
  WithLp.toLp 2 fun j => X.1 j - w j • actualMarkedBridgeGaussianTotal w s X

private def physicalCoefficient {r : ℕ} (w : Fin r → ℝ) (t : Blocks r) : Endpoint :=
  ∑ j, w j • t j

theorem continuous_actualMarkedBridgeGaussianTotal {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Continuous (actualMarkedBridgeGaussianTotal w s) := by
  unfold actualMarkedBridgeGaussianTotal
  apply Continuous.add _ (continuous_snd.const_smul s)
  apply continuous_finsetSum
  intro j _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).comp
    continuous_fst).const_smul (w j)

theorem continuous_actualMarkedBridgeGaussianResidual {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Continuous (actualMarkedBridgeGaussianResidual w s) := by
  unfold actualMarkedBridgeGaussianResidual
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r => Endpoint)).comp
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).comp continuous_fst).sub
    ((continuous_actualMarkedBridgeGaussianTotal w s).const_smul (w j))

private theorem actual_gaussian_char (t : Endpoint) :
    charFun (actualMarkedBridgeGaussianLaw : Measure Endpoint) t =
      Complex.exp (-(Q t : ℂ) / 2) := by
  change charFun (actualMarkedBridgeGaussianMeasure) t = _
  rw [actualMarkedBridgeGaussianMeasure, charFun_multivariateGaussian
    actualMarkedBridgeCovariance_posSemidef, actualMarkedBridgeCovariance_quadratic]
  simp [neg_div]

private theorem block_gaussian_char {r : ℕ} (t : Blocks r) :
    charFun (actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)) t =
      Complex.exp (-(∑ j, (Q (t j) : ℂ)) / 2) := by
  let : ∀ _ : Fin r, IsProbabilityMeasure (actualMarkedBridgeGaussianLaw : Measure Endpoint) :=
    fun _ => actualMarkedBridgeGaussianLaw.prop
  change charFun ((Measure.pi fun _ : Fin r => (actualMarkedBridgeGaussianLaw : Measure Endpoint))
    |>.map (WithLp.toLp 2)) t = _
  rw [charFun_pi]
  simp_rw [actual_gaussian_char, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

private theorem projection_inner {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r × Endpoint) (t : Blocks r) (u : Endpoint) :
    ⟪actualMarkedBridgeGaussianResidual w s X, t⟫ +
        ⟪actualMarkedBridgeGaussianTotal w s X, u⟫ =
      ⟪X.1, WithLp.toLp 2 (fun j => t j + w j • (u - physicalCoefficient w t))⟫ +
        ⟪X.2, s • (u - physicalCoefficient w t)⟫ := by
  let D := actualMarkedBridgeGaussianTotal w s X
  let v := physicalCoefficient w t
  have h₁ : ⟪actualMarkedBridgeGaussianResidual w s X, t⟫ = ⟪X.1, t⟫ - ⟪D, v⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change (∑ j, inner ℝ (X.1 j - w j • D) (t j)) = _
    simp only [inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib]
    unfold v physicalCoefficient
    rw [inner_sum]
    simp only [real_inner_smul_right]
  have h₂ : ⟪X.1, WithLp.toLp 2 (fun j => t j + w j • (u - v))⟫ =
      ⟪X.1, t⟫ + ⟪∑ j, w j • X.1 j, u - v⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change (∑ j, inner ℝ (X.1 j) (t j + w j • (u - v))) = _
    simp only [inner_add_right, real_inner_smul_right, Finset.sum_add_distrib,
      sum_inner, real_inner_smul_left]
  rw [h₁, h₂]
  change _ - ⟪D, v⟫ + ⟪D, u⟫ =
    _ + ⟪∑ j, w j • X.1 j, u - v⟫ + ⟪X.2, s • (u - v)⟫
  rw [real_inner_smul_right, ← real_inner_smul_left, add_assoc, ← inner_add_left]
  change _ - ⟪D, v⟫ + ⟪D, u⟫ = _ + ⟪D, u - v⟫
  rw [inner_sub_right]
  ring

/-- Exact characteristic function of the joint Gaussian bridge residual and its physical endpoint.
The exponent splits into the original bridge covariance and the true full endpoint covariance. -/
theorem actualMarkedBridgeGaussian_projection_characteristic {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) (t : Blocks r) (u : Endpoint) :
    let μ := ((actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
      (actualMarkedBridgeGaussianLaw : Measure Endpoint))
    (∫ X, Complex.exp
      (↑(⟪actualMarkedBridgeGaussianResidual w s X, t⟫ +
          ⟪actualMarkedBridgeGaussianTotal w s X, u⟫) * Complex.I) ∂μ) =
      Complex.exp ((-((∑ j, Q (t j)) - Q (physicalCoefficient w t)) : ℝ) / 2) *
        Complex.exp (-(Q u : ℂ) / 2) := by
  intro μ
  let v := physicalCoefficient w t
  let T : Blocks r := WithLp.toLp 2 fun j => t j + w j • (u - v)
  let U : Endpoint := s • (u - v)
  have hPhase (X : Blocks r × Endpoint) : Complex.exp
      (↑(⟪actualMarkedBridgeGaussianResidual w s X, t⟫ +
          ⟪actualMarkedBridgeGaussianTotal w s X, u⟫) * Complex.I) =
        Complex.exp (↑⟪X.1, T⟫ * Complex.I) * Complex.exp (↑⟪X.2, U⟫ * Complex.I) := by
    rw [projection_inner, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hPhase]
  dsimp [μ]
  rw [integral_prod_mul
    (fun x : Blocks r => Complex.exp (↑⟪x, T⟫ * Complex.I))
    (fun y : Endpoint => Complex.exp (↑⟪y, U⟫ * Complex.I))]
  change charFun (actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)) T *
    charFun (actualMarkedBridgeGaussianLaw : Measure Endpoint) U = _
  rw [block_gaussian_char, actual_gaussian_char, ← Complex.exp_add, ← Complex.exp_add]
  have hCov : (∑ j, Q (T j)) + Q U = (∑ j, Q (t j)) - Q v + Q u := by
    have hCoord : (v 0, v 1) = ∑ j, w j • (t j 0, t j 1) := by
      unfold v physicalCoefficient
      apply Prod.ext
      · simp [Finset.sum_apply, Prod.fst_sum]
      · simp [Finset.sum_apply, Prod.snd_sum]
    have h := actualMarkedBridgeGaussian_projection_quadratic w s hW
      (fun j => (t j 0, t j 1)) (u 0, u 1)
    dsimp only at h
    rw [← hCoord] at h
    exact h
  have hC := congrArg (fun x : ℝ => (x : ℂ)) hCov
  push_cast at hC
  congr 1
  push_cast
  linear_combination -hC / 2

private abbrev jointGaussian (r : ℕ) : Measure (Blocks r × Endpoint) :=
  (actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
    (actualMarkedBridgeGaussianLaw : Measure Endpoint)

private theorem variance_zero : Q (0 : Endpoint) = 0 := by
  change actualBCMarkedProjectionVariance (0, 0) = 0
  rw [actualBCMarkedProjectionVariance_quadratic]
  ring

private theorem total_char {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) (u : Endpoint) :
    charFun ((jointGaussian r).map (actualMarkedBridgeGaussianTotal w s)) u =
      Complex.exp (-(Q u : ℂ) / 2) := by
  have h := actualMarkedBridgeGaussian_projection_characteristic w s hW (0 : Blocks r) u
  simp only [inner_zero_right, zero_add, PiLp.zero_apply, variance_zero, Finset.sum_const_zero,
    physicalCoefficient, smul_zero, sub_zero, neg_zero, Complex.ofReal_zero, zero_div,
    Complex.exp_zero, one_mul] at h
  rw [charFun_apply, integral_map
    (continuous_actualMarkedBridgeGaussianTotal w s).measurable.aemeasurable]
  · exact h
  · exact (by fun_prop : Continuous (fun x : Endpoint =>
      Complex.exp (↑⟪x, u⟫ * Complex.I))).aestronglyMeasurable

private theorem residual_char {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) (t : Blocks r) :
    charFun ((jointGaussian r).map (actualMarkedBridgeGaussianResidual w s)) t =
      Complex.exp ((-((∑ j, Q (t j)) - Q (physicalCoefficient w t)) : ℝ) / 2) := by
  have h := actualMarkedBridgeGaussian_projection_characteristic w s hW t (0 : Endpoint)
  simp only [inner_zero_right, add_zero, variance_zero, Complex.ofReal_zero, neg_zero, zero_div,
    Complex.exp_zero,
    mul_one] at h
  rw [charFun_apply, integral_map
    (continuous_actualMarkedBridgeGaussianResidual w s).measurable.aemeasurable]
  · exact h
  · exact (by fun_prop : Continuous (fun x : Blocks r =>
      Complex.exp (↑⟪x, t⟫ * Complex.I))).aestronglyMeasurable

/-- The Gaussian total of the original blocks has the law of one original
marked Gaussian endpoint. -/
theorem actualMarkedBridgeGaussianTotal_map {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) :
    (jointGaussian r).map (actualMarkedBridgeGaussianTotal w s) =
      actualMarkedBridgeGaussianLaw := by
  exact Measure.ext_of_charFun (funext fun t => (total_char w s hW t).trans
    (actual_gaussian_char t).symm)

/-- The exact centered Gaussian bridge residual and its total are independent. -/
theorem actualMarkedBridgeGaussianResidual_indepFun {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) :
    IndepFun (actualMarkedBridgeGaussianResidual w s) (actualMarkedBridgeGaussianTotal w s)
      (jointGaussian r) := by
  have hR := (continuous_actualMarkedBridgeGaussianResidual w s).measurable
  have hD := (continuous_actualMarkedBridgeGaussianTotal w s).measurable
  rw [indepFun_iff_charFun_prod hR.aemeasurable hD.aemeasurable]
  intro t
  rw [residual_char w s hW, total_char w s hW, charFun_apply]
  have hT : Measurable (fun X : Blocks r × Endpoint => WithLp.toLp 2
      (actualMarkedBridgeGaussianResidual w s X, actualMarkedBridgeGaussianTotal w s X)) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (hR.prodMk hD)
  rw [integral_map hT.aemeasurable]
  · simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp] using
      actualMarkedBridgeGaussian_projection_characteristic w s hW t.ofLp.1 t.ofLp.2
  · exact (by fun_prop : Continuous (fun x : WithLp 2 (Blocks r × Endpoint) =>
      Complex.exp (↑⟪x, t⟫ * Complex.I))).aestronglyMeasurable

end WP.V5.Brownian.BC.OrdinaryOffspring
