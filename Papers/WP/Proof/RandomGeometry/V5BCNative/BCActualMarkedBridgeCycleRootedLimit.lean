import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeMinimumJointLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityGridMinimum

/-! The original cycle-lemma root and conditional arity interpolation converge jointly. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev RootedPath := ArityPath × Circle
private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The first original proper-prefix minimum, selected by the exact cyclic bridge lemma. -/
def actualMarkedBridgeGoodRotation {n : ℕ} (hn : 0 < n) (x : Word n) : Fin n :=
  (bridge_existsUnique_nonnegative_rotation hn
    (fun i => actualMarkedBridgeIntegerArityPartialSum x i.val)).choose

theorem actualMarkedBridgeGoodRotation_spec {n : ℕ} (hn : 0 < n) (x : Word n) :
    ∀ j, 0 ≤ bridgeCyclicPrefix (fun i => actualMarkedBridgeIntegerArityPartialSum x i.val)
      (actualMarkedBridgeGoodRotation hn x) j :=
  (bridge_existsUnique_nonnegative_rotation hn _).choose_spec.1

/-- Read the actual original interpolation and the actual discrete cyclic tree root together. -/
def actualMarkedBridgeCycleRootedPath {n : ℕ} (hn : 0 < n) (x : Word n) : RootedPath :=
  (actualMarkedWordArityPath x, ((actualMarkedBridgeArityGridTime
    (actualMarkedBridgeGoodRotation hn x).isLt.le : ℝ) : Circle))

private theorem actualMarkedWordArityPath_terminal {n : ℕ} (hn : 0 < n) (x : Word n)
    (hx : (actualMarkedWordSum x).1 = -1) :
    actualMarkedWordArityPath x t₁ = -(Real.sqrt (n : ℝ))⁻¹ := by
  have ht : t₁ = actualMarkedBridgeArityGridTime (n := n) (m := n) le_rfl := by
    apply Subtype.ext
    change 1 = (n : ℝ) / n
    exact (div_self (Nat.cast_ne_zero.2 hn.ne')).symm
  rw [ht, actualMarkedWordArityPath_grid hn le_rfl, actualMarkedBridgeArityGridHeight,
    ← actualMarkedBridgeIntegerArityPartialSum_cast]
  have hs : actualMarkedBridgeIntegerArityPartialSum x n = -1 := by
    unfold actualMarkedBridgeIntegerArityPartialSum
    simp only [Fin.isLt, ite_true]
    simpa only [actualMarkedWordSum, Prod.fst_sum] using hx
  simp [hs]

/-- The exact discrete cyclic root has at most twice the vanishing endpoint correction as
its excess above the minimum of the actual centered circle path. -/
theorem actualMarkedBridgeCycleRootedPath_gap {n : ℕ} (hn : 0 < n) (x : Word n)
    (hx : (actualMarkedWordSum x).1 = -1) :
    actualArityBridgeCircularGap (actualMarkedBridgeCycleRootedPath hn x) ≤
      2 * (Real.sqrt (n : ℝ))⁻¹ := by
  let Y := actualMarkedWordArityPath x
  let q := (Real.sqrt (n : ℝ))⁻¹
  let k := actualMarkedBridgeGoodRotation hn x
  let t := actualMarkedBridgeArityGridTime k.isLt.le
  let u := AddCircle.equivIco (1 : ℝ) 0 (actualArityBridgeCircularMinimum Y)
  let v : ArityTime := ⟨u, u.2.1, by simpa only [zero_add] using u.2.2.le⟩
  have hU : ((v : ℝ) : Circle) = actualArityBridgeCircularMinimum Y := by
    change ((u : ℝ) : Circle) = actualArityBridgeCircularMinimum Y
    exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))
  have hMin := (actualArityBridgeCircularGap_eq_zero_iff Y
    (actualArityBridgeCircularMinimum Y)).2 (actualArityBridgeCircularMinimum_minimizes Y)
  have hMinValue : actualArityBridgePeriodic Y (actualArityBridgeCircularMinimum Y) =
      actualArityBridgeMinimum (actualArityBridgePeriodic Y) := sub_eq_zero.mp hMin
  change actualArityBridgePeriodic Y (t : ℝ) -
    actualArityBridgeMinimum (actualArityBridgePeriodic Y) ≤ 2 * q
  rw [← hMinValue, ← hU, actualArityBridgePeriodic_apply, actualArityBridgePeriodic_apply]
  have hRead (r : ArityTime) : actualArityBridgeEndpointCentered Y r = Y r + (r : ℝ) * q := by
    change Y r - ((1 - (r : ℝ)) * Y actualMarkedArityTimeZero + (r : ℝ) * Y t₁) = _
    rw [actualMarkedWordArityPath_zero, actualMarkedWordArityPath_terminal hn x hx]
    dsimp [q]
    ring
  have hQ : 0 ≤ q := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hLow : Y t ≤ Y v + q := actualMarkedWordArityPath_goodRotation_approximateMinimum
    hn x hx k (actualMarkedBridgeGoodRotation_spec hn x) v
  rw [hRead, hRead]
  linarith [mul_le_of_le_one_left hQ t.2.2, mul_nonneg v.2.1 hQ]

private theorem conditioned_endpoint_ae (n : ℕ) (z : ℤ × ℤ) :
    ∀ᵐ x ∂actualMarkedBridgeConditioned n z, actualMarkedWordSum x = z := by
  apply ae_iff.2
  unfold actualMarkedBridgeConditioned
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (to_countable _).measurableSet]
  have he : {x : Word n | ¬ actualMarkedWordSum x = z} ∩
      {x : Word n | actualMarkedWordSum x = z} = ∅ := by
    ext x
    simp
  rw [he, measure_empty, mul_zero]

/-- The genuine joint law of the original scalar arity path and the good cycle root.
Inadmissible sizes are filled with the corresponding arity marginal and its true argmin. -/
def actualMarkedBridgeCycleRootedProbability (p : ProbabilityMeasure ArityPath)
    (n : ℕ) (z : ℤ × ℤ) : ProbabilityMeasure RootedPath :=
  if h : 0 < n ∧ 0 < actualMarkedBridgePointMass n z then
    ProbabilityMeasure.map
      ⟨actualMarkedBridgeConditioned n z, actualMarkedBridgeConditioned_probability h.2⟩
      (actualMarkedBridgeCycleRootedPath h.1)
  else (actualMarkedBridgeArityProbability p n z).map actualArityBridgeAttachMinimum

theorem actualMarkedBridgeCycleRootedProbability_fst (p : ProbabilityMeasure ArityPath)
    (n : ℕ) (z : ℤ × ℤ) :
    (actualMarkedBridgeCycleRootedProbability p n z).map Prod.fst =
      actualMarkedBridgeArityProbability p n z := by
  unfold actualMarkedBridgeCycleRootedProbability
  split
  · rename_i h
    have hArity : (actualMarkedBridgeArityProbability p n z : Measure ArityPath) =
        actualMarkedBridgeArityPathLaw n z := by
      simp [actualMarkedBridgeArityProbability, h.2]
    apply Subtype.ext
    refine Eq.trans ?_ hArity.symm
    change Measure.map Prod.fst
      (Measure.map (actualMarkedBridgeCycleRootedPath h.1) (actualMarkedBridgeConditioned n z)) =
        actualMarkedBridgeArityPathLaw n z
    rw [Measure.map_map continuous_fst.measurable (measurable_of_countable _)]
    rfl
  · apply Subtype.ext
    change Measure.map Prod.fst
      (Measure.map actualArityBridgeAttachMinimum
        (actualMarkedBridgeArityProbability p n z : Measure ArityPath)) = _
    rw [Measure.map_map continuous_fst.measurable measurable_actualArityBridgeAttachMinimum]
    exact Measure.map_id

private theorem actualMarkedBridgeCycleRootedProbability_ae_gap (p : ProbabilityMeasure ArityPath)
    (n : ℕ) (z : ℤ × ℤ) (hz : z.1 = -1) :
    ∀ᵐ v ∂(actualMarkedBridgeCycleRootedProbability p n z : Measure RootedPath),
      actualArityBridgeCircularGap v ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
  unfold actualMarkedBridgeCycleRootedProbability
  have hMeas : MeasurableSet {v : RootedPath | actualArityBridgeCircularGap v ≤
      2 * (Real.sqrt (n : ℝ))⁻¹} :=
    (isClosed_le continuous_actualArityBridgeCircularGap continuous_const).measurableSet
  split
  · rename_i h
    change ∀ᵐ v ∂(actualMarkedBridgeConditioned n z).map
      (actualMarkedBridgeCycleRootedPath h.1), _
    rw [ae_map_iff (measurable_of_countable _).aemeasurable hMeas]
    filter_upwards [conditioned_endpoint_ae n z] with x hx
    exact actualMarkedBridgeCycleRootedPath_gap h.1 x (hx ▸ hz)
  · change ∀ᵐ v ∂(actualMarkedBridgeArityProbability p n z : Measure ArityPath).map
      actualArityBridgeAttachMinimum, _
    rw [ae_map_iff measurable_actualArityBridgeAttachMinimum.aemeasurable hMeas]
    apply Eventually.of_forall
    intro y
    change actualArityBridgeCircularGap (y, actualArityBridgeCircularMinimum y) ≤ _
    rw [(actualArityBridgeCircularGap_eq_zero_iff _ _).2
      (actualArityBridgeCircularMinimum_minimizes y)]
    positivity

/-- The original conditioned words, with the true discrete cycle root, converge jointly to
the original centered continuous Wiener bridge with its actual minimum root. -/
theorem actualMarkedBridgeCycleRootedProbability_joint_limit
    (p : ProbabilityMeasure ArityPath) (z : ℕ → ℤ × ℤ) (d : ℝ)
    (hEnd : ∀ᶠ n in atTop, (z n).1 = -1)
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 (0, d))) :
    Tendsto (fun n => actualMarkedBridgeCycleRootedProbability p n (z n)) atTop
      (𝓝 ((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum)) := by
  apply actualArityBridgeMinimum_joint_weak_limit
  · simpa only [actualMarkedBridgeCycleRootedProbability_fst] using
      actualMarkedBridgeArity_weak_Wiener_limit p z hz
  · simpa only [actualMarkedBridgeCycleRootedProbability_fst] using
      actualMarkedBridgeArityProbability_tight p z hz
  · intro ε hε
    have hSmall : Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
    filter_upwards [hEnd, hSmall.eventually (eventually_lt_nhds hε)] with n hn hSmallN
    exact (actualMarkedBridgeCycleRootedProbability_ae_gap p n (z n) hn).mono
      (fun _ h => h.trans hSmallN.le)

end WP.V5.Brownian.BC.OrdinaryOffspring
