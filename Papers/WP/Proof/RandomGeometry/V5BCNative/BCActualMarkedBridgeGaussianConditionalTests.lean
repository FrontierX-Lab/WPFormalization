import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianOrthogonalReadout
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual terminal density and the independent Gaussian bridge give the same tests. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Pair := ℝ × ℝ
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem density_pos (d : Pair) : 0 < actualMarkedBridgeGaussianDensity d := by
  unfold actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

private theorem continuous_density : Continuous actualMarkedBridgeGaussianDensity := by
  unfold actualMarkedBridgeGaussianDensity
  fun_prop

private theorem measurable_physicalWeight {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Measurable (fun X : Blocks r × Pair => ENNReal.ofReal
      (actualMarkedBridgeGaussianMultiblockWeight
        (actualMarkedBridgeGaussianPhysicalParameters w s X.2) X.1)) := by
  let R (x : Blocks r) := actualMarkedBridgeBlockLinearReadout w x
  have hR : Continuous R := continuous_actualMarkedBridgeBlockLinearReadout.comp
    (continuous_const.prodMk continuous_id)
  have hSub : Continuous (fun X : Blocks r × Pair => X.2 - R X.1) :=
    continuous_snd.sub (hR.comp continuous_fst)
  have hResidual : Continuous (fun X : Blocks r × Pair => s⁻¹ • (X.2 - R X.1)) :=
    hSub.const_smul s⁻¹
  have hEq (X : Blocks r × Pair) :
      actualMarkedBridgeGaussianMultiblockWeight (actualMarkedBridgeGaussianPhysicalParameters
        w s X.2) X.1 =
      ((s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity (s⁻¹ • (X.2 - R X.1))) /
        actualMarkedBridgeGaussianDensity X.2 := by
    apply (eq_div_iff (density_pos X.2).ne').2
    rw [mul_comm, actualMarkedBridgeGaussianPhysicalWeight_mul_density]
  simp_rw [hEq]
  exact ((continuous_const.mul (continuous_density.comp hResidual)).div
    (continuous_density.comp continuous_snd)
    (fun X => (density_pos X.2).ne')).measurable.ennreal_ofReal

private theorem masked_joint_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ξ : Measure X) (ν : Measure Y) [SigmaFinite ν] [SFinite μ] [SFinite ξ]
    (D : X × Y → ℝ≥0∞) (hD : Measurable D) (T : X × Y → X) (hT : Measurable T)
    (hJoint : ((ξ.prod ν).map (fun X => (T X, X.2))) = (μ.prod ν).withDensity D)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (fun y => ∫⁻ x, D (x, y) * g x ∂μ) =ᵐ[ν]
      (fun y => ∫⁻ x, g (T (x, y)) ∂ξ) := by
  have hDg : Measurable (fun X : X × Y => D X * g X.1) := hD.mul (hg.comp measurable_fst)
  have hTg := hg.comp hT
  have hLeft := hDg.lintegral_prod_left' (μ := μ)
  have hRight := hTg.lintegral_prod_left' (μ := ξ)
  apply (withDensity_eq_iff_of_sigmaFinite hLeft.aemeasurable hRight.aemeasurable).mp
  apply (Measure.ext_iff_lintegral _).mpr
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hLeft hf,
    lintegral_withDensity_eq_lintegral_mul _ hRight hf]
  let H (X : X × Y) := g X.1 * f X.2
  have hH : Measurable H := (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  let U (X : X × Y) := (T X, X.2)
  have hU : Measurable U := hT.prodMk measurable_snd
  have hLp : Measurable (fun X : X × Y => (D X * g X.1) * f X.2) :=
    hDg.mul (hf.comp measurable_snd)
  have hRp : Measurable (fun X : X × Y => g (T X) * f X.2) :=
    hTg.mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ y, ∫⁻ x, (D (x, y) * g x) * f y ∂μ ∂ν := by
      apply lintegral_congr
      intro y
      exact (lintegral_mul_const _ (hDg.comp measurable_prodMk_right)).symm
    _ = ∫⁻ X, (D X * g X.1) * f X.2 ∂μ.prod ν := (lintegral_prod_symm' _ hLp).symm
    _ = ∫⁻ X, H X ∂(μ.prod ν).withDensity D := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hD hH]
      exact lintegral_congr fun X => mul_assoc _ _ _
    _ = ∫⁻ X, H X ∂(ξ.prod ν).map U := by rw [hJoint]
    _ = ∫⁻ X, g (T X) * f X.2 ∂ξ.prod ν := lintegral_map hH hU
    _ = ∫⁻ y, ∫⁻ x, g (T (x, y)) * f y ∂ξ ∂ν := lintegral_prod_symm' _ hRp
    _ = _ := by
      apply lintegral_congr
      intro y
      exact lintegral_mul_const _ (hTg.comp measurable_prodMk_right)

/-- Under the true full Gaussian endpoint, the original local-limit weighting agrees almost
everywhere with the same test of the independent Gaussian residual translated to that endpoint. -/
theorem actualMarkedBridgeGaussianConditional_lintegral_ae {r : ℕ} (w : Fin r → ℝ)
    {s : ℝ} (hs : 0 < s) (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1)
    (g : Blocks r → ℝ≥0∞) (hg : Measurable g) :
    (fun d => ∫⁻ x, ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight
        (actualMarkedBridgeGaussianPhysicalParameters w s d) x) * g x
      ∂(actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r))) =ᵐ[
        actualMarkedBridgeGaussianCoordinateMeasure]
      (fun d => ∫⁻ x, g (actualMarkedBridgeGaussianShift w x d)
        ∂actualMarkedBridgeGaussianResidualMeasure w s) := by
  let μ : Measure (Blocks r) := actualMarkedBridgeMultiblockGaussianLaw r
  let ν := actualMarkedBridgeGaussianCoordinateMeasure
  let ξ := actualMarkedBridgeGaussianResidualMeasure w s
  let D (X : Blocks r × Pair) := ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight
    (actualMarkedBridgeGaussianPhysicalParameters w s X.2) X.1)
  have hQ : (ξ.prod ν).map (fun X => (actualMarkedBridgeGaussianShift w X.1 X.2, X.2)) =
      (μ.prod ν).withDensity D :=
    (actualMarkedBridgeGaussian_joint_eq_independent_shift w s hW).symm.trans
      (actualMarkedBridgeGaussian_disintegration w hs)
  let : IsProbabilityMeasure ξ := by
    unfold ξ actualMarkedBridgeGaussianResidualMeasure
    infer_instance
  exact masked_joint_ae μ ξ ν D (measurable_physicalWeight w s) _
    (continuous_actualMarkedBridgeGaussianShift w).measurable hQ g hg

end WP.V5.Brownian.BC.OrdinaryOffspring
