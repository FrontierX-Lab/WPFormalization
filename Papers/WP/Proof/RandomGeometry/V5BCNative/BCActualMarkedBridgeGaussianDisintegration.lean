import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianTerminalDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockProbability

/-! The original Gaussian block weights are the true conditional family at the physical endpoint. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Pair := ℝ × ℝ
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)
private abbrev ρ : Measure Pair := volume

/-- The exact Gaussian likelihood parameters given physical square-root block scales. -/
def actualMarkedBridgeGaussianPhysicalParameters {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (d : Pair) : MarkedBridgeMultiblockParameters r :=
  ((s ^ 2)⁻¹, s⁻¹, fun j => s⁻¹ * w j, d)

private theorem density_pos (d : Pair) : 0 < actualMarkedBridgeGaussianDensity d := by
  unfold actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

private theorem readout_scale {r : ℕ} (w : Fin r → ℝ) (t : ℝ) (X : Blocks r) :
    actualMarkedBridgeBlockLinearReadout (fun j => t * w j) X =
      t • actualMarkedBridgeBlockLinearReadout w X := by
  simp only [actualMarkedBridgeBlockLinearReadout, Finset.smul_sum, mul_smul]

/-- The product of the original full endpoint density and the normalized Gaussian bridge
weight is exactly the density of the original terminal block given the prefix. -/
theorem actualMarkedBridgeGaussianPhysicalWeight_mul_density {r : ℕ}
    (w : Fin r → ℝ) (s : ℝ) (X : Blocks r) (d : Pair) :
    actualMarkedBridgeGaussianDensity d *
      actualMarkedBridgeGaussianMultiblockWeight (actualMarkedBridgeGaussianPhysicalParameters
        w s d) X =
      (s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity
        (s⁻¹ • (d - actualMarkedBridgeBlockLinearReadout w X)) := by
  let u := actualMarkedBridgeBlockLinearReadout w X
  have hPack : (fun y : Pair => (actualMarkedBridgePack y 0, actualMarkedBridgePack y 1)) = id :=
    rfl
  unfold actualMarkedBridgeGaussianMultiblockWeight actualMarkedBridgeGaussianPrefixWeight
  change actualMarkedBridgeGaussianDensity d * ((s ^ 2)⁻¹ *
      (actualMarkedBridgeGaussianDensity (s⁻¹ • d -
        (1 : ℝ) • (fun y : Pair => (actualMarkedBridgePack y 0, actualMarkedBridgePack y 1))
          (actualMarkedBridgeBlockLinearReadout (fun j => s⁻¹ * w j) X)) /
        actualMarkedBridgeGaussianDensity d)) =
    (s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity (s⁻¹ • (d - u))
  rw [hPack, id_eq, one_smul, readout_scale, ← smul_sub]
  dsimp only [u]
  field_simp [(density_pos d).ne']

private theorem physicalWeight_ennreal_mul {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r) (d : Pair) :
    ENNReal.ofReal (actualMarkedBridgeGaussianDensity d) *
      ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight
        (actualMarkedBridgeGaussianPhysicalParameters w s d) X) =
      ENNReal.ofReal ((s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity
        (s⁻¹ • (d - actualMarkedBridgeBlockLinearReadout w X))) := by
  rw [← ENNReal.ofReal_mul (density_pos d).le,
    actualMarkedBridgeGaussianPhysicalWeight_mul_density]

/-- Joint law of the original unconditioned Gaussian blocks and their physical total endpoint. -/
def actualMarkedBridgeGaussianBlocksAndEndpoint {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Measure (Blocks r × Pair) :=
  (((actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r))).prod
    actualMarkedBridgeGaussianCoordinateMeasure).map
      (fun X => (X.1, s • X.2 + actualMarkedBridgeBlockLinearReadout w X.1))

private theorem measurable_endpoint {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Measurable (fun X : Blocks r × Pair => (X.1, s • X.2 +
      actualMarkedBridgeBlockLinearReadout w X.1)) := by
  have h : Continuous (actualMarkedBridgeBlockLinearReadout w) :=
    continuous_actualMarkedBridgeBlockLinearReadout.comp (continuous_const.prodMk continuous_id)
  have hs : Measurable (fun X : Blocks r × Pair => s • X.2) :=
    measurable_snd.const_smul s
  exact measurable_fst.prodMk (hs.add (h.measurable.comp measurable_fst))

instance actualMarkedBridgeGaussianCoordinateMeasure_probability :
    IsProbabilityMeasure actualMarkedBridgeGaussianCoordinateMeasure := by
  have hEq :
      actualMarkedBridgeGaussianCoordinateMeasure.map actualMarkedBridgePack =
        actualMarkedBridgeGaussianMeasure := actualMarkedBridgeGaussianMeasure_eq_density.symm
  have hP : IsProbabilityMeasure (actualMarkedBridgeGaussianCoordinateMeasure.map
      actualMarkedBridgePack) := hEq.symm ▸ actualMarkedBridgeGaussianLaw.prop
  exact Measure.isProbabilityMeasure_of_map
    continuous_actualMarkedBridgePack.measurable.aemeasurable

private theorem joint_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (T : X → Y → Y) (D : X × Y → ℝ≥0∞)
    (hT : Measurable (Function.uncurry T)) (hD : Measurable D)
    (hMap : ∀ x, ν.map (T x) = ν.withDensity (fun y => D (x, y))) :
    (μ.prod ν).map (fun x => (x.1, T x.1 x.2)) = (μ.prod ν).withDensity D := by
  let S (x : X × Y) := (x.1, T x.1 x.2)
  have hS : Measurable S := measurable_fst.prodMk hT
  apply (Measure.ext_iff_lintegral _).mpr
  intro g hg
  change (∫⁻ x, g x ∂(μ.prod ν).map S) = ∫⁻ x, g x ∂(μ.prod ν).withDensity D
  rw [lintegral_map hg hS, lintegral_withDensity_eq_lintegral_mul _ hD hg]
  change (∫⁻ x, (g ∘ S) x ∂μ.prod ν) = ∫⁻ x, (D * g) x ∂μ.prod ν
  rw [lintegral_prod _ (hg.comp hS).aemeasurable, lintegral_prod _ (hD.mul hg).aemeasurable]
  apply lintegral_congr
  intro x
  have hgx : Measurable (fun y => g (x, y)) := hg.comp measurable_prodMk_left
  have hdx : Measurable (fun y => D (x, y)) := hD.comp measurable_prodMk_left
  have hTx : Measurable (T x) := hT.comp measurable_prodMk_left
  change (∫⁻ y, g (x, T x y) ∂ν) = ∫⁻ y, D (x, y) * g (x, y) ∂ν
  rw [← lintegral_map hgx hTx, hMap x, lintegral_withDensity_eq_lintegral_mul _ hdx hgx]
  rfl

/-- The conditional family from the original local limit disintegrates the true joint Gaussian
law at the physical terminal endpoint. -/
theorem actualMarkedBridgeGaussian_disintegration {r : ℕ} (w : Fin r → ℝ) {s : ℝ} (hs : 0 < s) :
    actualMarkedBridgeGaussianBlocksAndEndpoint w s =
      ((actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
        actualMarkedBridgeGaussianCoordinateMeasure).withDensity
          (fun X => ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight
            (actualMarkedBridgeGaussianPhysicalParameters w s X.2) X.1)) := by
  let ν : Measure (Blocks r) := actualMarkedBridgeMultiblockGaussianLaw r
  let η := actualMarkedBridgeGaussianCoordinateMeasure
  let R (x : Blocks r) := actualMarkedBridgeBlockLinearReadout w x
  let f (d : Pair) := ENNReal.ofReal (actualMarkedBridgeGaussianDensity d)
  let D (X : Blocks r × Pair) :=
    ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight
      (actualMarkedBridgeGaussianPhysicalParameters w s X.2) X.1)
  have hR : Measurable R :=
    (continuous_actualMarkedBridgeBlockLinearReadout.comp
      (continuous_const.prodMk continuous_id)).measurable
  have hfreal : Continuous actualMarkedBridgeGaussianDensity := by
    unfold actualMarkedBridgeGaussianDensity
    fun_prop
  have hf : Measurable f := hfreal.measurable.ennreal_ofReal
  have hDen (x : Pair) : actualMarkedBridgeGaussianDensity x ≠ 0 := (density_pos x).ne'
  have hSub : Measurable (fun X : Blocks r × Pair => X.2 - R X.1) :=
    measurable_snd.sub (hR.comp measurable_fst)
  have hScale : Measurable (fun X : Blocks r × Pair => s⁻¹ • (X.2 - R X.1)) :=
    (measurable_const_smul s⁻¹).comp hSub
  have hWeight : Measurable D := by
    have hEq (X : Blocks r × Pair) :
        actualMarkedBridgeGaussianMultiblockWeight
          (actualMarkedBridgeGaussianPhysicalParameters w s X.2) X.1 =
        ((s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity (s⁻¹ • (X.2 - R X.1))) /
          actualMarkedBridgeGaussianDensity X.2 := by
      apply (eq_div_iff (hDen X.2)).2
      rw [mul_comm, actualMarkedBridgeGaussianPhysicalWeight_mul_density]
    unfold D
    simp_rw [hEq]
    exact ((measurable_const.mul (hfreal.measurable.comp hScale)).div
      (hfreal.measurable.comp measurable_snd)).ennreal_ofReal
  let : IsProbabilityMeasure η :=
    actualMarkedBridgeGaussianCoordinateMeasure_probability
  let T (x : Blocks r) (d : Pair) := s • d + R x
  have hT : Measurable (Function.uncurry T) :=
    measurable_snd.comp (measurable_endpoint w s)
  change (ν.prod η).map (fun X => (X.1, T X.1 X.2)) = (ν.prod η).withDensity D
  apply joint_map_withDensity ν η T D hT hWeight
  intro x
  change actualMarkedBridgeGaussianTerminalMeasure s (R x) =
    (ρ.withDensity f).withDensity (fun d => D (x, d))
  have hDx : Measurable (fun d => D (x, d)) := hWeight.comp measurable_prodMk_left
  rw [actualMarkedBridgeGaussianTerminalMeasure_density hs, ← withDensity_mul ρ hf hDx]
  congr 1
  funext d
  exact (physicalWeight_ennreal_mul w s x d).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
