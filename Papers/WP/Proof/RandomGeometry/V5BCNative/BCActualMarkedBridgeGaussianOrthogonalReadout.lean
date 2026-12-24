import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianProjection
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianDisintegration

/-! The Gaussian endpoint joint law recovered from its independent orthogonal bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Pair := ℝ × ℝ
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)
private abbrev originalGaussian (r : ℕ) : Measure (Blocks r × Endpoint) :=
  (actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
    (actualMarkedBridgeGaussianLaw : Measure Endpoint)

private def unpack (y : Endpoint) : Pair := (y 0, y 1)

private theorem continuous_unpack : Continuous unpack :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)

/-- Add the indicated endpoint back along the original time direction. -/
def actualMarkedBridgeGaussianShift {r : ℕ} (w : Fin r → ℝ)
    (X : Blocks r) (d : Pair) : Blocks r :=
  WithLp.toLp 2 fun j => X j + w j • actualMarkedBridgePack d

/-- The law of the centered orthogonal bridge increments. -/
def actualMarkedBridgeGaussianResidualMeasure {r : ℕ} (w : Fin r → ℝ) (s : ℝ) :
    Measure (Blocks r) :=
  (originalGaussian r).map (actualMarkedBridgeGaussianResidual w s)

theorem continuous_actualMarkedBridgeGaussianShift {r : ℕ} (w : Fin r → ℝ) :
    Continuous (Function.uncurry (actualMarkedBridgeGaussianShift w)) := by
  unfold Function.uncurry actualMarkedBridgeGaussianShift
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r => Endpoint)).comp
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).comp continuous_fst).add
    ((continuous_actualMarkedBridgePack.comp continuous_snd).const_smul (w j))

private theorem pack_unpack (x : Endpoint) : actualMarkedBridgePack (unpack x) = x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem gaussian_coords_roundtrip :
    (actualMarkedBridgeGaussianLaw : Measure Endpoint).map unpack =
      actualMarkedBridgeGaussianCoordinateMeasure := by
  change actualMarkedBridgeGaussianMeasure.map unpack = _
  rw [actualMarkedBridgeGaussianMeasure_eq_density, Measure.map_map continuous_unpack.measurable
    continuous_actualMarkedBridgePack.measurable]
  change actualMarkedBridgeGaussianCoordinateMeasure.map (unpack ∘ actualMarkedBridgePack) = _
  have h : unpack ∘ actualMarkedBridgePack = id := rfl
  rw [h, Measure.map_id]

private theorem unpack_total {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r) (d : Pair) :
    unpack (actualMarkedBridgeGaussianTotal w s (X, actualMarkedBridgePack d)) =
      s • d + actualMarkedBridgeBlockLinearReadout w X := by
  unfold unpack actualMarkedBridgeGaussianTotal actualMarkedBridgeBlockLinearReadout
  apply Prod.ext
  · simp [Finset.sum_apply, Prod.fst_sum, actualMarkedBridgePack, add_comm]
  · simp [Finset.sum_apply, Prod.snd_sum, actualMarkedBridgePack, add_comm]

private theorem shift_restores_prefix {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (X : Blocks r × Endpoint) :
    actualMarkedBridgeGaussianShift w (actualMarkedBridgeGaussianResidual w s X)
      (unpack (actualMarkedBridgeGaussianTotal w s X)) = X.1 := by
  apply PiLp.ext
  intro j
  change X.1 j - w j • actualMarkedBridgeGaussianTotal w s X +
    w j • actualMarkedBridgePack (unpack (actualMarkedBridgeGaussianTotal w s X)) = X.1 j
  rw [pack_unpack, sub_add_cancel]

private theorem original_prod_pack (r : ℕ) :
    ((actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
      actualMarkedBridgeGaussianCoordinateMeasure).map (Prod.map id actualMarkedBridgePack) =
        originalGaussian r := by
  rw [← Measure.map_prod_map _ _ measurable_id continuous_actualMarkedBridgePack.measurable,
    Measure.map_id]
  congr 1
  exact actualMarkedBridgeGaussianMeasure_eq_density.symm

/-- The same exact joint law admits the independent orthogonal-bridge representation.
The first component is the bridge residual translated by the observed physical endpoint. -/
theorem actualMarkedBridgeGaussian_joint_eq_independent_shift {r : ℕ} (w : Fin r → ℝ) (s : ℝ)
    (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) :
    actualMarkedBridgeGaussianBlocksAndEndpoint w s =
      ((actualMarkedBridgeGaussianResidualMeasure w s).prod
        actualMarkedBridgeGaussianCoordinateMeasure).map
          (fun X => (actualMarkedBridgeGaussianShift w X.1 X.2, X.2)) := by
  let A : Blocks r × Pair → Blocks r × Pair := fun X =>
    (actualMarkedBridgeGaussianShift w X.1 X.2, X.2)
  let B : Blocks r × Endpoint → Blocks r × Pair := fun X =>
    (X.1, unpack (actualMarkedBridgeGaussianTotal w s X))
  let T : Blocks r × Endpoint → Blocks r × Pair := fun X =>
    (actualMarkedBridgeGaussianResidual w s X, unpack (actualMarkedBridgeGaussianTotal w s X))
  have hA : Measurable A := (continuous_actualMarkedBridgeGaussianShift w).measurable.prodMk
    measurable_snd
  have hR := (continuous_actualMarkedBridgeGaussianResidual w s).measurable
  have hD := (continuous_actualMarkedBridgeGaussianTotal w s).measurable
  have hB : Measurable B := measurable_fst.prodMk (continuous_unpack.measurable.comp hD)
  have hT : Measurable T := hR.prodMk (continuous_unpack.measurable.comp hD)
  have hInd := actualMarkedBridgeGaussianResidual_indepFun w s hW
  have hMap := (hInd.comp measurable_id continuous_unpack.measurable).map_prod_eq_prod_map_map
    hR.aemeasurable (continuous_unpack.measurable.comp hD).aemeasurable
  change (originalGaussian r).map T = (actualMarkedBridgeGaussianResidualMeasure w s).prod
    ((originalGaussian r).map (unpack ∘ actualMarkedBridgeGaussianTotal w s)) at hMap
  rw [← Measure.map_map continuous_unpack.measurable hD,
    actualMarkedBridgeGaussianTotal_map w s hW, gaussian_coords_roundtrip] at hMap
  change _ = (((actualMarkedBridgeGaussianResidualMeasure w s).prod
    actualMarkedBridgeGaussianCoordinateMeasure).map A)
  rw [← hMap, Measure.map_map hA hT]
  have hAT : A ∘ T = B := by
    funext X
    exact Prod.ext (shift_restores_prefix w s X) rfl
  rw [hAT, ← original_prod_pack r, Measure.map_map hB
    (measurable_id.prodMap continuous_actualMarkedBridgePack.measurable)]
  unfold actualMarkedBridgeGaussianBlocksAndEndpoint
  congr 1
  funext X
  exact Prod.ext rfl (unpack_total w s X.1 X.2).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
