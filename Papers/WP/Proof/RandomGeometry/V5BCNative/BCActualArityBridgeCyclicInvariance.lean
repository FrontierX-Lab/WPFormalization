import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCircularVariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw

/-! Circular rotation preserves the law of the original centered Wiener bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev A := actualBCMarkedProjectionVariance (1, 0)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private def t₀ : Time := ⟨0, le_rfl, zero_le_one⟩
private def t₁ : Time := ⟨1, zero_le_one, le_rfl⟩
private def X (t : Time) (B : WienerPath) : ℝ := actualMarkedBridgeCenteredWiener B t

private def representative (u : Circle) : Time :=
  let x := AddCircle.equivIco (1 : ℝ) 0 u
  ⟨x, x.2.1, by simpa only [zero_add] using x.2.2.le⟩

private theorem representative_circle (u : Circle) : ((representative u : ℝ) : Circle) = u :=
  AddCircle.coe_equivIco

private def cyclicIncrement (u : Circle) (s : Time) (B : WienerPath) :=
  X (representative (u + (s : ℝ))) B - X (representative u) B

private theorem gaussian_cyclicIncrement (u : Circle) :
    IsGaussianProcess (cyclicIncrement u) W := by
  classical
  apply actualMarkedBridgeCenteredWiener_isGaussianProcess.of_isGaussianProcess
  intro t
  let a := representative (u + (t : ℝ))
  let b := representative u
  let T : Finset Time := {a, b}
  let L (s : Time) (h : s ∈ T) : (T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨s, h⟩
  refine ⟨T, L a (by simp [T]) - L b (by simp [T]), ?_⟩
  intro B
  rfl

private theorem actual_centerZero_map :
    actualMarkedBridgeWiener 0 = actualMarkedBridgeCenteredWiener := by
  funext B
  ext t
  change actualMarkedBridgeCenteredWiener B t + (t : ℝ) * 0 = _
  simp

private theorem centered_ae_pinned :
    ∀ᵐ B ∂W, X t₀ B = 0 ∧ X t₁ B = 0 := by
  have h0 : ∀ᵐ B ∂W, B 0 = 0 := by
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  filter_upwards [h0] with B hB
  constructor
  · change Real.sqrt _ * (B ((0 : ℝ).toNNReal) - 0 * B 1) = 0
    simp [hB]
  · change Real.sqrt _ * (B ((1 : ℝ).toNNReal) - 1 * B 1) = 0
    simp

private theorem eval_circularRotation_ae (u : Circle) (t : Time) :
    (fun B => actualArityBridgeCircularRotation (actualMarkedBridgeCenteredWiener B) u t)
      =ᵐ[W] cyclicIncrement u t := by
  filter_upwards [centered_ae_pinned] with B h
  have hRead (v : Circle) :
      actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B) v =
        X (representative v) B := by
    calc
      _ = actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B)
          (representative v : ℝ) := congrArg _ (representative_circle v).symm
      _ = _ := ?_
    rw [actualArityBridgePeriodic_apply]
    change X (representative v) B -
      ((1 - (representative v : ℝ)) * X t₀ B + (representative v : ℝ) * X t₁ B) = _
    simp [h.1, h.2]
  change actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B) (u + (t : ℝ)) -
    actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B) u = _
  rw [hRead, hRead]
  rfl

private theorem eval_mean (t : Time) : (∫ B, X t B ∂W) = 0 := by
  change (∫ B : WienerPath, actualMarkedBridgeCenteredWiener B t ∂W) = _
  simpa only [actual_centerZero_map, mul_zero] using actualMarkedBridgeWiener_mean 0 t

private theorem eval_memLp (t : Time) : MemLp (X t) 2 W :=
  (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private theorem variance_difference (a b : Time) :
    Var[X a - X b; W] =
      let δ := dist ((a : ℝ) : Circle) ((b : ℝ) : Circle)
      A * (δ * (1 - δ)) :=
  actualCenteredArityBridge_increment_variance a b

private theorem dist_add_cancel_left (u v w : Circle) : dist (u + v) (u + w) = dist v w := by
  simp only [dist_eq_norm, add_sub_add_left_eq_sub]

private theorem variance_cyclicIncrement (u : Circle) (t : Time) :
    Var[cyclicIncrement u t; W] = Var[X t; W] := by
  have hL : Var[cyclicIncrement u t; W] =
      let δ := dist (((t : ℝ) : Circle)) 0
      A * (δ * (1 - δ)) := by
    change Var[X (representative (u + (t : ℝ))) - X (representative u); W] = _
    rw [variance_difference, representative_circle, representative_circle]
    have he : dist (u + ((t : ℝ) : Circle)) u = dist ((t : ℝ) : Circle) 0 := by
      simpa only [add_zero] using dist_add_cancel_left u ((t : ℝ) : Circle) 0
    rw [he]
  have hR : Var[X t; W] = Var[X t - X t₀; W] :=
    variance_congr (by
      filter_upwards [centered_ae_pinned] with B h
      change X t B = X t B - X t₀ B
      rw [h.1, sub_zero])
  rw [hL, hR, variance_difference]
  rfl

private theorem variance_cyclicIncrement_sub (u : Circle) (s t : Time) :
    Var[cyclicIncrement u s - cyclicIncrement u t; W] = Var[X s - X t; W] := by
  have hEq : cyclicIncrement u s - cyclicIncrement u t =
      X (representative (u + (s : ℝ))) - X (representative (u + (t : ℝ))) := by
    funext B
    simp only [Pi.sub_apply, cyclicIncrement]
    ring
  rw [hEq, variance_difference, variance_difference, representative_circle,
    representative_circle, dist_add_cancel_left]

/-- The exact continuous rotation by any deterministic time preserves the genuine centered
Wiener bridge law with the original arity variance. -/
theorem actualMarkedBridgeWienerLaw_cyclic_invariance (u : Circle) :
    (actualMarkedBridgeWienerLaw 0).map (fun x => actualArityBridgeCircularRotation x u) =
      actualMarkedBridgeWienerLaw 0 := by
  let P := actualMarkedBridgeCenteredWiener
  let θ (x : Path) := actualArityBridgeCircularRotation x u
  let R := θ ∘ P
  have hθ : Continuous θ := continuous_actualArityBridgeCircularRotation.comp
    (continuous_id.prodMk continuous_const)
  have hP : Measurable P := by
    change Measurable actualMarkedBridgeCenteredWiener
    rw [← actual_centerZero_map]
    exact measurable_actualMarkedBridgeWiener 0
  have hR : Measurable R := hθ.measurable.comp hP
  have hG := actualMarkedBridgeCenteredWiener_isGaussianProcess
  have hI := gaussian_cyclicIncrement u
  have hGauss : IsGaussianProcess (fun t B => R B t) W :=
    hI.congr (fun t => (eval_circularRotation_ae u t).symm)
  have hMean (t : Time) : (∫ B, R B t ∂W) = ∫ B, P B t ∂W := by
    have he : (∫ B, R B t ∂W) = ∫ B, cyclicIncrement u t B ∂W :=
      integral_congr_ae (eval_circularRotation_ae u t)
    rw [he]
    change (∫ B, X (representative (u + (t : ℝ))) B - X (representative u) B ∂W) =
      ∫ B, X t B ∂W
    rw [integral_sub ((eval_memLp _).integrable (by norm_num))
      ((eval_memLp _).integrable (by norm_num)), eval_mean, eval_mean, eval_mean, sub_zero]
  have hCov (s t : Time) :
      cov[fun B => R B s, fun B => R B t; W] = cov[X s, X t; W] := by
    have hSl := (hI.hasGaussianLaw_eval s).memLp_two
    have hTl := (hI.hasGaussianLaw_eval t).memLp_two
    have hV := variance_cyclicIncrement_sub u s t
    rw [variance_sub hSl hTl, variance_sub (eval_memLp s) (eval_memLp t),
      variance_cyclicIncrement, variance_cyclicIncrement] at hV
    have hS : (fun B => R B s) =ᵐ[W] cyclicIncrement u s := eval_circularRotation_ae u s
    have hT : (fun B => R B t) =ᵐ[W] cyclicIncrement u t := eval_circularRotation_ae u t
    have he : cov[fun B => R B s, fun B => R B t; W] =
        cov[cyclicIncrement u s, cyclicIncrement u t; W] := by
      unfold covariance
      rw [integral_congr_ae hS, integral_congr_ae hT]
      apply integral_congr_ae
      filter_upwards [hS, hT] with B hs ht
      rw [hs, ht]
    rw [he]
    linarith
  have he := gaussian_continuous_readout_law_eq W W R P hR hP hGauss hG hMean hCov
  apply Subtype.ext
  change Measure.map θ (Measure.map (actualMarkedBridgeWiener 0) W) =
    Measure.map (actualMarkedBridgeWiener 0) W
  rw [actual_centerZero_map, Measure.map_map hθ.measurable hP]
  exact he

end WP.V5.Brownian.BC.OrdinaryOffspring
