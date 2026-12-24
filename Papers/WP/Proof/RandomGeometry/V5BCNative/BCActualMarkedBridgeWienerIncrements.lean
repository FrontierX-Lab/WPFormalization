import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerCandidate
import Mathlib.Probability.Independence.Basic

/-! The normalized underlying Wiener increments use the actual original arity variance. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)

/-- The real arity marginal of one actual normalized Gaussian block. -/
def actualMarkedBridgeArityGaussian : Measure ℝ := gaussianReal 0 A.toNNReal

/-- The arity law of a single block is the first marginal of the true marked Gaussian. -/
theorem actualMarkedBridgeGaussian_map_arity :
    (actualMarkedBridgeGaussianLaw : Measure (EuclideanSpace ℝ (Fin 2))).map (fun x => x 0) =
      actualMarkedBridgeArityGaussian := by
  change (multivariateGaussian 0 actualMarkedBridgeCovariance).map (fun x => x 0) = _
  rw [(measurePreserving_eval_multivariateGaussian actualMarkedBridgeCovariance_posSemidef
    (i := 0)).map_eq]
  rfl

/-- Scale an actual Wiener increment to the unit block arity variance. -/
def actualMarkedBridgeNormalizedWienerIncrement {r : ℕ} (t : Fin (r + 1) → ℝ≥0)
    (j : Fin r) (B : WienerPath) : ℝ :=
  (Real.sqrt A / Real.sqrt ((t j.succ : ℝ) - (t j.castSucc : ℝ))) *
    (B (t j.succ) - B (t j.castSucc))

theorem measurable_actualMarkedBridgeNormalizedWienerIncrement {r : ℕ}
    (t : Fin (r + 1) → ℝ≥0) (j : Fin r) :
    Measurable (actualMarkedBridgeNormalizedWienerIncrement t j) := by
  unfold actualMarkedBridgeNormalizedWienerIncrement
  exact measurable_const.mul
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

/-- A positive-length physical Wiener increment has the actual single-block arity law. -/
theorem actualMarkedBridgeNormalizedWienerIncrement_hasLaw {r : ℕ}
    (t : Fin (r + 1) → ℝ≥0) (j : Fin r) (h : t j.castSucc < t j.succ) :
    HasLaw (actualMarkedBridgeNormalizedWienerIncrement t j) actualMarkedBridgeArityGaussian W := by
  let u := t j.succ
  let v := t j.castSucc
  let l := (u : ℝ) - (v : ℝ)
  let c := Real.sqrt A / Real.sqrt l
  have hl : 0 < l := sub_pos.mpr h
  have hA : 0 ≤ A := (actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)).le
  let hB := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hLaw := gaussianReal_const_mul (hB.hasLaw_sub u v) c
  have hV : NNReal.mk (c ^ 2) (sq_nonneg c) * nndist (u : ℝ) (v : ℝ) = A.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, coe_nndist, Real.dist_eq,
      abs_of_pos hl]
    change c ^ 2 * l = A
    unfold c
    rw [div_pow, Real.sq_sqrt hA, Real.sq_sqrt hl.le]
    field_simp [hl.ne']
  refine ⟨hLaw.aemeasurable, hLaw.map_eq.trans ?_⟩
  simp only [mul_zero, actualMarkedBridgeArityGaussian]
  exact congrArg (gaussianReal 0) hV

/-- On every actual strictly increasing finite time mesh, the independently normalized Wiener
increments have the product of the original arity marginal laws. -/
theorem actualMarkedBridgeNormalizedWienerIncrements_map {r : ℕ}
    (t : Fin (r + 1) → ℝ≥0) (ht : StrictMono t) :
    W.map (fun B j => actualMarkedBridgeNormalizedWienerIncrement t j B) =
      Measure.pi (fun _ : Fin r => actualMarkedBridgeArityGaussian) := by
  let h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let X (j : Fin r) (B : WienerPath) := B (t j.succ) - B (t j.castSucc)
  let C (j : Fin r) (v : ℝ) := (Real.sqrt A /
    Real.sqrt ((t j.succ : ℝ) - (t j.castSucc : ℝ))) * v
  have hI : iIndepFun X W := h.hasIndepIncrements r t ht.monotone
  have hG := hI.comp C (fun j => by unfold C; fun_prop)
  have hG' : iIndepFun (actualMarkedBridgeNormalizedWienerIncrement t) W := hG
  rw [hG'.map_fun_eq_pi_map
    (fun j => (measurable_actualMarkedBridgeNormalizedWienerIncrement t j).aemeasurable)]
  congr 1
  funext j
  exact (actualMarkedBridgeNormalizedWienerIncrement_hasLaw t j
    (ht (show j.castSucc < j.succ from Fin.castSucc_lt_succ))).map_eq

end WP.V5.Brownian.BC.OrdinaryOffspring
