import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw

/-! The continuous Gaussian bridge with the original marked arity scale and endpoint. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)

private def timeNN (t : ArityTime) : ℝ≥0 := (t : ℝ).toNNReal

private theorem timeNN_apply (t : ArityTime) : (timeNN t : ℝ) = (t : ℝ) :=
  Real.coe_toNNReal _ t.2.1

private theorem timeNN_le_one (t : ArityTime) : timeNN t ≤ 1 := by
  change (timeNN t : ℝ) ≤ (1 : ℝ)
  rw [timeNN_apply]
  exact t.2.2

private theorem continuous_timeNN : Continuous timeNN := by
  change Continuous (fun t : ArityTime => ((t : ℝ).toNNReal))
  exact continuous_real_toNNReal.comp continuous_subtype_val

/-- The centered arity process uses the original variance and the actual standard Wiener law. -/
def actualMarkedBridgeCenteredWiener (B : WienerPath) : ArityPath :=
  ⟨fun t => Real.sqrt A * (B (timeNN t) - (t : ℝ) * B 1),
    continuous_const.mul
      ((B.continuous.comp continuous_timeNN).sub (continuous_subtype_val.mul continuous_const))⟩

/-- The endpoint of the original arity bridge is added as the literal linear mean path. -/
def actualMarkedBridgeWiener (e : ℝ) (B : WienerPath) : ArityPath :=
  ⟨fun t => actualMarkedBridgeCenteredWiener B t + (t : ℝ) * e,
    (actualMarkedBridgeCenteredWiener B).continuous.add
      (continuous_subtype_val.mul continuous_const)⟩

theorem measurable_actualMarkedBridgeWiener (e : ℝ) : Measurable (actualMarkedBridgeWiener e) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun B : WienerPath =>
    Real.sqrt A * (B (timeNN t) - (t : ℝ) * B 1) + (t : ℝ) * e)
  exact (measurable_const.mul ((ContinuousMap.measurable_eval (timeNN t)).sub
    (measurable_const.mul (ContinuousMap.measurable_eval 1)))).add measurable_const

/-- The actual candidate continuous bridge law on the original unit traversal time domain. -/
def actualMarkedBridgeWienerLaw (e : ℝ) : ProbabilityMeasure ArityPath :=
  standardWienerPathLaw.map (actualMarkedBridgeWiener e)

private theorem centeredWiener_eval_memLp (t : ArityTime) :
    MemLp (fun B => actualMarkedBridgeCenteredWiener B t) 2 W := by
  let B (u : ℝ≥0) (w : WienerPath) := w u
  have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hLp (u : ℝ≥0) : MemLp (B u) 2 W := (h.hasLaw_eval u).hasGaussianLaw.memLp_two
  exact ((hLp (timeNN t)).sub ((hLp 1).const_mul (t : ℝ))).const_mul (Real.sqrt A)

/-- The candidate path mean is the original normalized arity endpoint times physical time. -/
theorem actualMarkedBridgeWiener_mean (e : ℝ) (t : ArityTime) :
    (∫ B, actualMarkedBridgeWiener e B t ∂W) = (t : ℝ) * e := by
  have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hI (u : ℝ≥0) : Integrable (fun B : WienerPath => B u) W :=
    (h.hasLaw_eval u).hasGaussianLaw.integrable
  change (∫ B : WienerPath, actualMarkedBridgeCenteredWiener B t + (t : ℝ) * e ∂W) = _
  rw [integral_add ((centeredWiener_eval_memLp t).integrable (by norm_num)) (integrable_const _)]
  change (∫ B : WienerPath, Real.sqrt A * (B (timeNN t) - (t : ℝ) * B 1) ∂W) +
    (∫ _ : WienerPath, (t : ℝ) * e ∂W) = _
  rw [integral_const_mul, integral_sub (hI (timeNN t)) ((hI 1).const_mul _), integral_const_mul,
    h.integral_eval (timeNN t), h.integral_eval 1]
  simp

/-- The candidate path covariance is the original variance times the unit Brownian bridge kernel. -/
theorem actualMarkedBridgeWiener_covariance (e : ℝ) (s t : ArityTime) :
    cov[fun B => actualMarkedBridgeWiener e B s,
      fun B => actualMarkedBridgeWiener e B t; W] =
      A * (min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by
  let h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let B (u : ℝ≥0) (x : WienerPath) := x u
  have hLp (u : ℝ≥0) : MemLp (B u) 2 W := (h.hasLaw_eval u).hasGaussianLaw.memLp_two
  let U (j : ArityTime) := B (timeNN j) - (j : ℝ) • B 1
  have hU (j : ArityTime) : MemLp (U j) 2 W := (hLp _).sub ((hLp 1).const_smul _)
  have hC (j : ArityTime) : Integrable (fun B => actualMarkedBridgeCenteredWiener B j) W :=
    (centeredWiener_eval_memLp j).integrable (by norm_num)
  change cov[(fun B => actualMarkedBridgeCenteredWiener B s + (s : ℝ) * e),
    (fun B => actualMarkedBridgeCenteredWiener B t + (t : ℝ) * e); W] = _
  rw [covariance_add_const_left (hC s), covariance_add_const_right (hC t)]
  change cov[Real.sqrt A • U s, Real.sqrt A • U t; W] = _
  rw [covariance_smul_left, covariance_smul_right]
  unfold U
  rw [covariance_sub_left (hLp _) ((hLp 1).const_smul _) (hU t)]
  rw [covariance_smul_left, covariance_sub_right (hLp _) (hLp _) ((hLp 1).const_smul _),
    covariance_sub_right (hLp _) (hLp _) ((hLp 1).const_smul _)]
  simp only [B, covariance_smul_right, h.covariance_eval, min_eq_left (timeNN_le_one s),
    min_eq_right (timeNN_le_one t), min_self,
    timeNN_apply, NNReal.coe_one, NNReal.coe_min]
  have hA : 0 ≤ A := (actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)).le
  rw [← mul_assoc, Real.mul_self_sqrt hA]
  ring

/-- The centered candidate really is Gaussian at every finite set of physical times. -/
theorem actualMarkedBridgeCenteredWiener_isGaussianProcess :
    IsGaussianProcess (fun t B => actualMarkedBridgeCenteredWiener B t) W := by
  classical
  let h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  apply h.isGaussianProcess.of_isGaussianProcess
  intro t
  let S : Finset ℝ≥0 := {timeNN t, 1}
  let E (u : ℝ≥0) (hu : u ∈ S) : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨u, hu⟩
  refine ⟨S, Real.sqrt A • (E (timeNN t) (by simp [S]) - (t : ℝ) • E 1 (by simp [S])), ?_⟩
  simp [E, actualMarkedBridgeCenteredWiener]

end WP.V5.Brownian.BC.OrdinaryOffspring
