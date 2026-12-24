import Papers.WP.Proof.Probability.OriginalWienerVectorBridge
import Papers.WP.Proof.Probability.GaussianRadialWiener
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ConditionalProbability

/-! Pin the original three-coordinate Wiener radius by shrinking a terminal
ball. This is weak convergence on the entire compact path space. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

abbrev WienerTerminalVector := EuclideanSpace ℝ (Fin 3)

private abbrev P := radialWienerCoordinatesLaw
private abbrev W := standardWienerPathLaw.toMeasure

/-- The terminal value of the literal original three-coordinate path. -/
def wienerTerminalVector (T : ℝ≥0) (B : RadialWienerCoordinates) : WienerTerminalVector :=
  toLp 2 (wienerTerminalCoordinates T B)

theorem measurable_wienerTerminalVector (T : ℝ≥0) : Measurable (wienerTerminalVector T) :=
  (PiLp.continuous_toLp _ _).measurable.comp (measurable_wienerTerminalCoordinates T)

private theorem terminalCoordinates_law (T : ℝ≥0) :
    P.map (wienerTerminalCoordinates T) = Measure.pi (fun _ : Fin 3 => gaussianReal 0 T) := by
  have hm : Measurable (fun w : C(ℝ≥0,ℝ) => w T) := ContinuousMap.measurable_eval T
  change (Measure.pi fun _ : Fin 3 => W).map (fun B i => B i T) = _
  rw [Measure.pi_map_pi (f := fun (_ : Fin 3) (w : C(ℝ≥0,ℝ)) => w T) (fun _ => hm.aemeasurable),
    coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval T |>.map_eq]

private theorem vectorBridge_joint (T : ℝ≥0) (hT : 0 < T) :
    P.map (fun B => (wienerTerminalVector T B,wienerVectorBridge T B)) =
      (P.map (wienerTerminalVector T)).prod (P.map (wienerVectorBridge T)) := by
  let H (B : RadialWienerCoordinates) :=
    (wienerTerminalCoordinates T B,wienerVectorBridge T B)
  let J := Prod.map (toLp 2 : WienerTerminalCoordinates → WienerTerminalVector)
    (id : VectorBridgeCoordinates T → VectorBridgeCoordinates T)
  have hH : Measurable H :=
    (measurable_wienerTerminalCoordinates T).prodMk (measurable_wienerVectorBridge T)
  have hJ : Measurable J := (PiLp.continuous_toLp _ _).measurable.prodMap measurable_id
  have hLaw : P.map H = (P.map (wienerTerminalCoordinates T)).prod (P.map (wienerVectorBridge T)) := by
    rw [terminalCoordinates_law]
    exact original_wienerVectorBridge_joint_law T hT
  change P.map (J ∘ H) = _
  rw [← Measure.map_map hJ hH, hLaw,
    ← Measure.map_prod_map _ _ (PiLp.continuous_toLp _ _).measurable measurable_id,
    Measure.map_map (PiLp.continuous_toLp _ _).measurable (measurable_wienerTerminalCoordinates T),
    Measure.map_id]
  rfl

/-- Both residual and endpoint remain on the original product sample
after restriction and normalization by an arbitrary terminal event. -/
theorem wienerVectorBridge_condition_terminal (T : ℝ≥0) (hT : 0 < T)
    (S : Set WienerTerminalVector) (hS : MeasurableSet S) :
    (ProbabilityTheory.cond P (wienerTerminalVector T ⁻¹' S)).map
      (fun B => (wienerTerminalVector T B,wienerVectorBridge T B)) =
      (ProbabilityTheory.cond (P.map (wienerTerminalVector T)) S).prod (P.map (wienerVectorBridge T)) := by
  let J (B : RadialWienerCoordinates) := (wienerTerminalVector T B,wienerVectorBridge T B)
  let V := P.map (wienerTerminalVector T)
  let C := P.map (wienerVectorBridge T)
  have hJ : Measurable J :=
    (measurable_wienerTerminalVector T).prodMk (measurable_wienerVectorBridge T)
  have hPre : J ⁻¹' (S ×ˢ (univ : Set (VectorBridgeCoordinates T))) =
      wienerTerminalVector T ⁻¹' S := by
    ext B
    simp [J]
  have hMass : P (wienerTerminalVector T ⁻¹' S) = V S :=
    (Measure.map_apply (measurable_wienerTerminalVector T) hS).symm
  have hJoint : P.map J = V.prod C := vectorBridge_joint T hT
  have hRest : (P.restrict (wienerTerminalVector T ⁻¹' S)).map J = (V.restrict S).prod C := by
    rw [← hPre, ← Measure.restrict_map hJ (hS.prod MeasurableSet.univ),
      hJoint, Measure.restrict_prod_eq_prod_univ]
  change (ProbabilityTheory.cond P (wienerTerminalVector T ⁻¹' S)).map J = (ProbabilityTheory.cond V S).prod C
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hJ.aemeasurable, hRest, hMass, Measure.prod_smul_left]

private def terminalBallEvent (T : ℝ≥0) (r : ℝ) : Set RadialWienerCoordinates :=
  wienerTerminalVector T ⁻¹' Metric.ball (0 : WienerTerminalVector) r

private theorem positive_terminalBallEvent (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 < r) :
    0 < P (terminalBallEvent T r) := by
  let F (B : RadialWienerCoordinates) := radialWiener B T
  have hF : Measurable F := (ContinuousMap.measurable_eval T).comp measurable_radialWiener
  have hEv : terminalBallEvent T r =ᵐ[P] F ⁻¹' Iio r := by
    filter_upwards [ae_radialWiener_eq_norm] with B hB
    change (wienerTerminalVector T B ∈ Metric.ball (0 : WienerTerminalVector) r) = (F B ∈ Iio r)
    rw [Metric.mem_ball, dist_zero_right, mem_Iio]
    exact congrArg (fun x : ℝ => x < r) (hB T).symm
  rw [measure_congr hEv, ← Measure.map_apply hF measurableSet_Iio, original_radialWiener_entrance T hT,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hSet : Iio r ∩ Ioi (0:ℝ) = Ioo (0:ℝ) r := by ext x; simp [and_comm]
  rw [hSet]
  let f (y : ℝ) := ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y
  have hf : Measurable f := (by unfold f; fun_prop)
  change 0 < ∫⁻ y in Ioo (0:ℝ) r, f y
  rw [setLIntegral_pos_iff hf]
  have hSub : Ioo (0:ℝ) r ⊆ Function.support f ∩ Ioo (0:ℝ) r := by
    intro y hy
    refine ⟨?_,hy⟩
    change f y ≠ 0
    have hTreal : 0 < (T:ℝ) := by exact_mod_cast hT
    have hfpos : 0 < ENNReal.ofReal (2*y^2/(T:ℝ)) :=
      ENNReal.ofReal_pos.mpr (div_pos (mul_pos (by norm_num) (pow_pos hy.1 _)) hTreal)
    exact mul_ne_zero hfpos.ne' (gaussianPDF_pos 0 hT.ne' y).ne'
  apply lt_of_lt_of_le _ (measure_mono hSub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hr

/-- The original probability measure conditioned on its actual terminal ball. -/
def wienerTerminalBallConditioned (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure RadialWienerCoordinates :=
  ⟨ProbabilityTheory.cond P (terminalBallEvent T r),cond_isProbabilityMeasure (positive_terminalBallEvent T hT r hr).ne'⟩

private def terminalLaw (T : ℝ≥0) : Measure WienerTerminalVector :=
  P.map (wienerTerminalVector T)

private instance (T : ℝ≥0) : IsProbabilityMeasure (terminalLaw T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_wienerTerminalVector T).aemeasurable).2 inferInstance

private theorem terminalLaw_ball_pos (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 < r) :
    0 < terminalLaw T (Metric.ball 0 r) := by
  change 0 < (P.map (wienerTerminalVector T)) (Metric.ball 0 r)
  rw [Measure.map_apply (measurable_wienerTerminalVector T) Metric.isOpen_ball.measurableSet]
  exact positive_terminalBallEvent T hT r hr

private def conditionedTerminalLaw (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure WienerTerminalVector :=
  ⟨ProbabilityTheory.cond (terminalLaw T) (Metric.ball 0 r),cond_isProbabilityMeasure (terminalLaw_ball_pos T hT r hr).ne'⟩

private def zeroTerminalLaw : ProbabilityMeasure WienerTerminalVector :=
  ⟨Measure.dirac 0, inferInstance⟩

private theorem conditionedTerminalLaw_ball_mass (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 < r) :
    (conditionedTerminalLaw T hT r hr).toMeasure (Metric.ball 0 r) = 1 := by
  change ProbabilityTheory.cond (terminalLaw T) (Metric.ball 0 r) (Metric.ball 0 r) = 1
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_self, ENNReal.inv_mul_cancel (terminalLaw_ball_pos T hT r hr).ne' (measure_ne_top _ _)]

private theorem tendsto_conditionedTerminalLaw (T : ℝ≥0) (hT : 0 < T)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hLimit : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => conditionedTerminalLaw T hT (r n) (hr n)) atTop (𝓝 zeroTerminalLaw) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  change Measure.dirac (0:WienerTerminalVector) G ≤ _
  rw [Measure.dirac_apply' _ hG.measurableSet]
  by_cases h0 : (0:WienerTerminalVector) ∈ G
  · rw [indicator_of_mem h0]
    obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hG _ h0
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hLimit.eventually (gt_mem_nhds hδ)] with n hn
    have hSub : Metric.ball (0:WienerTerminalVector) (r n) ⊆ G :=
      (Metric.ball_subset_ball hn.le).trans hBall
    calc
      (1:ℝ≥0∞) = (conditionedTerminalLaw T hT (r n) (hr n)).toMeasure (Metric.ball 0 (r n)) :=
        (conditionedTerminalLaw_ball_mass T hT (r n) (hr n)).symm
      _ ≤ _ := measure_mono hSub
  · rw [indicator_of_notMem h0]
    exact zero_le

/-- The actual compact radial paths conditioned on shrinking terminal balls
converge weakly to the original compact pinned radial bridge. -/
theorem tendsto_wienerCompactRadius_terminalPinning (T : ℝ≥0) (hT : 0 < T)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hLimit : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (wienerTerminalBallConditioned T hT (r n) (hr n)).map (wienerCompactRadius T))
      atTop (𝓝 (ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure RadialWienerCoordinates)
        (wienerCompactPinnedRadius T))) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  let ν : ProbabilityMeasure (VectorBridgeCoordinates T) :=
    ⟨P.map (wienerVectorBridge T),
      (Measure.isProbabilityMeasure_map_iff (measurable_wienerVectorBridge T).aemeasurable).2 inferInstance⟩
  let E (n : ℕ) := conditionedTerminalLaw T hT (r n) (hr n)
  let F (p : WienerTerminalVector × VectorBridgeCoordinates T) :=
    reconstructWienerRadius T (ofLp p.1,p.2)
  have hF : Continuous F := (continuous_reconstructWienerRadius T).comp
    (((PiLp.continuous_ofLp _ _).comp continuous_fst).prodMk continuous_snd)
  let J (B : RadialWienerCoordinates) := (wienerTerminalVector T B,wienerVectorBridge T B)
  have hJ : Measurable J :=
    (measurable_wienerTerminalVector T).prodMk (measurable_wienerVectorBridge T)
  have hMixed : Tendsto (fun n => (E n).prod ν) atTop (𝓝 (zeroTerminalLaw.prod ν)) := by
    have hE := tendsto_conditionedTerminalLaw T hT r hr hLimit
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hE.prodMk_nhds tendsto_const_nhds)
  have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hMixed hF
  have hPath : (fun n => (wienerTerminalBallConditioned T hT (r n) (hr n)).map (wienerCompactRadius T)) =
      fun n => ((E n).prod ν).map F := by
    funext n
    apply Subtype.ext
    change (ProbabilityTheory.cond P (terminalBallEvent T (r n))).map (wienerCompactRadius T) =
      ((ProbabilityTheory.cond (terminalLaw T) (Metric.ball 0 (r n))).prod (P.map (wienerVectorBridge T))).map F
    have hC : (ProbabilityTheory.cond P (terminalBallEvent T (r n))).map J =
        (ProbabilityTheory.cond (terminalLaw T) (Metric.ball 0 (r n))).prod (P.map (wienerVectorBridge T)) :=
      wienerVectorBridge_condition_terminal T hT (Metric.ball 0 (r n)) Metric.isOpen_ball.measurableSet
    rw [← hC, Measure.map_map hF.measurable hJ]
    rfl
  have hPinned : ((zeroTerminalLaw.prod ν).map F) =
      ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure RadialWienerCoordinates)
        (wienerCompactPinnedRadius T) := by
    apply Subtype.ext
    change ((Measure.dirac (0:WienerTerminalVector)).prod (P.map (wienerVectorBridge T))).map F =
      P.map (wienerCompactPinnedRadius T)
    rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left,
      Measure.map_map (hF.measurable.comp measurable_prodMk_left) (measurable_wienerVectorBridge T)]
    rfl
  rw [hPath, ← hPinned]
  exact hMapped

end WP.Probability.Wiener
