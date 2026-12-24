import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerMesh
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianConditionalPointwise
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityProportionalLimit

/-! The original conditional arity finite-dimensional limit is the actual Wiener bridge law. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped Topology NNReal BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem physical_parameters_of_proportions {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j < 1) (d : ℝ × ℝ) :
    actualMarkedBridgeProportionalParameters a d =
      actualMarkedBridgeGaussianPhysicalParameters (fun j => Real.sqrt (a j))
        (Real.sqrt (1 - ∑ j, a j)) d := by
  let t := 1 - ∑ j, a j
  have ht : 0 ≤ t := (sub_pos.mpr hA).le
  unfold actualMarkedBridgeProportionalParameters actualMarkedBridgeGaussianPhysicalParameters
  change (1 / t, Real.sqrt (1 / t), fun j => Real.sqrt (a j / t), d) =
    (((Real.sqrt t)^2)⁻¹, (Real.sqrt t)⁻¹,
      fun j => (Real.sqrt t)⁻¹ * Real.sqrt (a j), d)
  rw [Real.sq_sqrt ht, one_div, Real.sqrt_inv]
  have hfun : (fun j => Real.sqrt (a j / t)) =
      (fun j => (Real.sqrt t)⁻¹ * Real.sqrt (a j)) := by
    funext j
    rw [Real.sqrt_div (ha j), div_eq_mul_inv, mul_comm]
  rw [hfun]

private theorem measurable_all_gaussian_arities {r : ℕ} :
    Measurable (actualMarkedBridgeAllGaussianArities (r := r)) := by
  apply measurable_pi_iff.mpr
  intro i
  let C := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [actualMarkedBridgeAllGaussianArities, Fin.snoc_last, Function.comp_def] using
      C.measurable.comp (measurable_snd : Measurable (Prod.snd : Blocks r × Endpoint → Endpoint))
  · simpa only [actualMarkedBridgeAllGaussianArities, Fin.snoc_castSucc, Function.comp_def] using
      C.measurable.comp ((PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).measurable.comp
        (measurable_fst : Measurable (Prod.fst : Blocks r × Endpoint → Blocks r)))

/-- At every original proportional grid, the true conditional Gaussian arity values have
exactly the finite-dimensional law of the original normalized continuous Wiener bridge. -/
theorem actualMarkedBridgeGaussianArity_finite_eq_Wiener {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 < a j) (hA : ∑ j, a j < 1) (d : ℝ × ℝ) :
    (actualMarkedBridgeGaussianMultiblockMeasure (actualMarkedBridgeProportionalParameters a d)).map
      (actualMarkedBridgeArityBlockValues (fun j => Real.sqrt (a j))) =
    (actualMarkedBridgeWienerLaw d.1 : Measure ArityPath).map
      (actualMarkedBridgeArityEvaluation
        (actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le)) := by
  let w (j : Fin r) := Real.sqrt (a j)
  let s := Real.sqrt (1 - ∑ j, a j)
  let τ := actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le
  let M := actualMarkedBridgeProportionalAllLengths a
  have hM (j : Fin (r + 1)) : 0 < M j := actualMarkedBridgeProportionalAllLengths_pos a ha hA j
  let t := actualMarkedBridgeTimeMesh M (fun j => (hM j).le)
  have ht : StrictMono t := actualMarkedBridgeTimeMesh_strictMono M hM
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hA)
  have hW : (∑ j, (w j)^2) + s^2 = 1 := by
    dsimp [w, s]
    rw [Real.sq_sqrt (sub_pos.mpr hA).le]
    simp_rw [fun j => Real.sq_sqrt (ha j).le]
    ring
  let F := actualMarkedBridgeArityBlockValues w
  let G := actualMarkedBridgeScalarGaussianReadout a d.1
  let T := (actualMarkedBridgeGaussianShift w · d)
  let R := actualMarkedBridgeGaussianResidual w s
  let N (B : WienerPath) (j : Fin (r + 1)) := actualMarkedBridgeNormalizedWienerIncrement t j B
  have hF : Continuous F := continuous_actualMarkedBridgeArityBlockValues.comp
    (continuous_const.prodMk continuous_id)
  have hG : Continuous G := continuous_actualMarkedBridgeScalarGaussianReadout a d.1
  have hT : Continuous T := (continuous_actualMarkedBridgeGaussianShift w).comp
    (continuous_id.prodMk continuous_const)
  have hR : Measurable R := (continuous_actualMarkedBridgeGaussianResidual w s).measurable
  have hN : Measurable N := measurable_pi_iff.mpr fun j =>
    measurable_actualMarkedBridgeNormalizedWienerIncrement t j
  have hEval : Continuous (actualMarkedBridgeArityEvaluation τ) :=
    continuous_actualMarkedBridgeArityEvaluation.comp (continuous_const.prodMk continuous_id)
  change Measure.map F
    (actualMarkedBridgeGaussianMultiblockMeasure (actualMarkedBridgeProportionalParameters a d)) =
      Measure.map (actualMarkedBridgeArityEvaluation τ)
        (actualMarkedBridgeWienerLaw d.1 : Measure ArityPath)
  rw [physical_parameters_of_proportions a (fun j => (ha j).le) hA d,
    actualMarkedBridgeGaussianConditional_measure_eq_shift w hs hW,
    Measure.map_map hF.measurable hT.measurable]
  unfold actualMarkedBridgeGaussianResidualMeasure
  rw [Measure.map_map (hF.measurable.comp hT.measurable) hR]
  have hRead : (F ∘ T) ∘ R = G ∘ actualMarkedBridgeAllGaussianArities :=
    funext fun X => actualMarkedBridgeGaussianShift_arity_readout a (fun j => (ha j).le) d X
  rw [hRead, ← Measure.map_map hG.measurable measurable_all_gaussian_arities,
    actualMarkedBridgeAllGaussianArities_map,
    ← actualMarkedBridgeNormalizedWienerIncrements_map t ht,
    Measure.map_map hG.measurable hN]
  change W.map (G ∘ N) = (W.map (actualMarkedBridgeWiener d.1)).map
    (actualMarkedBridgeArityEvaluation τ)
  rw [Measure.map_map hEval.measurable (measurable_actualMarkedBridgeWiener d.1)]
  have h0 : ∀ᵐ B ∂W, B 0 = 0 := by
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  apply Measure.map_congr
  filter_upwards [h0] with B hB
  exact actualMarkedBridgeProportionalWiener_readout a ha hA d.1 B hB

/-- The original endpoint-conditioned arity interpolation converges to the genuine Wiener
bridge on every proportional time grid. -/
theorem actualMarkedBridgeArity_finite_dimensional_Wiener_limit {r : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (ha : ∀ j, 0 < a j) (hA : ∑ j, a j < 1)
    (z : ℕ → ℤ × ℤ) {d₀ : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d₀))
    (f : EuclideanSpace ℝ (Fin r) →ᵇ ℝ) :
    let τ := actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le
    Tendsto (fun n => ∫ x, f (actualMarkedBridgeArityEvaluation τ x)
      ∂actualMarkedBridgeArityPathLaw n (z n)) atTop
        (𝓝 (∫ x, f (actualMarkedBridgeArityEvaluation τ x)
          ∂(actualMarkedBridgeWienerLaw d₀.1 : Measure ArityPath))) := by
  intro τ
  let F := actualMarkedBridgeArityBlockValues (fun j => Real.sqrt (a j))
  let E := actualMarkedBridgeArityEvaluation τ
  have hF : Continuous F := continuous_actualMarkedBridgeArityBlockValues.comp
    (continuous_const.prodMk continuous_id)
  have hE : Continuous E := continuous_actualMarkedBridgeArityEvaluation.comp
    (continuous_const.prodMk continuous_id)
  have h := actualMarkedBridgeGaussianArity_finite_eq_Wiener a ha hA d₀
  change Measure.map F
    (actualMarkedBridgeGaussianMultiblockMeasure (actualMarkedBridgeProportionalParameters a d₀)) =
      Measure.map E (actualMarkedBridgeWienerLaw d₀.1 : Measure ArityPath) at h
  have heq := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin r)) => ∫ x, f x ∂ν) h
  rw [integral_map hF.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hE.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable] at heq
  exact heq ▸ actualMarkedBridgeArityPath_proportional_finite_dimensional_limit hr a ha hA z hz f

end WP.V5.Brownian.BC.OrdinaryOffspring
