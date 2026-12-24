import Papers.WP.Proof.Probability.OriginalRadialPinningDensity
import Papers.WP.Proof.Probability.OriginalRadialGapMarkov

/-! The original terminal radial-ball transition, normalized against a
common quadratic entrance mass. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Topology

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev P := radialWienerCoordinatesLaw

private theorem tendsto_lintegral_shrinking_intervals
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ n, ∀ᵐ y ∂(μ n).toMeasure, y ∈ Ioo (0:ℝ) (r n))
    (f : ℝ → ℝ≥0∞) (v : ℝ≥0∞) (hf : Tendsto f (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun n => ∫⁻ y, f y ∂(μ n).toMeasure) atTop (𝓝 v) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hbv⟩ := exists_between ha
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhdsWithin_iff.mp (hf.eventually (lt_mem_nhds hbv))
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
    have hDom : ∀ᵐ y ∂(μ n).toMeasure, b ≤ f y := by
      filter_upwards [hμ n] with y hy
      have hball : y ∈ Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy.1]
        exact hy.2.trans hn
      exact (hSub ⟨hball, hy.1⟩).le
    refine hab.trans_le ?_
    calc
      b = ∫⁻ _y, b ∂(μ n).toMeasure := by simp
      _ ≤ _ := lintegral_mono_ae hDom
  · intro a ha
    obtain ⟨b,hvb,hba⟩ := exists_between ha
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhdsWithin_iff.mp (hf.eventually (gt_mem_nhds hvb))
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
    have hDom : ∀ᵐ y ∂(μ n).toMeasure, f y ≤ b := by
      filter_upwards [hμ n] with y hy
      have hball : y ∈ Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy.1]
        exact hy.2.trans hn
      exact (hSub ⟨hball,hy.1⟩).le
    refine lt_of_le_of_lt ?_ hba
    calc
      _ ≤ ∫⁻ _y, b ∂(μ n).toMeasure := lintegral_mono_ae hDom
      _ = b := by simp

private def quadraticReference (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0:ℝ) r)).withDensity (fun y => ENNReal.ofReal (y^2))

/-- The common entrance mass for every transition into a shrinking
interval at zero. -/
def radialTerminalBallReferenceMass (r : ℝ) : ℝ≥0∞ :=
  quadraticReference r univ

private theorem quadraticReference_pos (r : ℝ) (hr : 0 < r) :
    0 < radialTerminalBallReferenceMass r := by
  unfold radialTerminalBallReferenceMass quadraticReference
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_pos_iff (by fun_prop)]
  have hFull : Ioo (0:ℝ) r ⊆ Function.support (fun y => ENNReal.ofReal (y^2)) ∩ Ioo 0 r := by
    intro y hy
    exact ⟨(ENNReal.ofReal_pos.mpr (pow_pos hy.1 2)).ne',hy⟩
  have hVolume : 0 < volume (Ioo (0:ℝ) r) := by rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_pos]; exact hr
  exact hVolume.trans_le (measure_mono hFull)

private theorem quadraticReference_ne_top (r : ℝ) :
    radialTerminalBallReferenceMass r ≠ ⊤ := by
  unfold radialTerminalBallReferenceMass quadraticReference
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hDom : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) r), ENNReal.ofReal (y^2) ≤ ENNReal.ofReal (r^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := r))] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ hy.1.le hy.2.le _
  refine ne_of_lt ((lintegral_mono_ae hDom).trans_lt ?_)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,univ_inter, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private def quadraticReferenceNormalized (r : ℝ) (hr : 0 < r) : ProbabilityMeasure ℝ :=
  let m := radialTerminalBallReferenceMass r
  ⟨m⁻¹ • quadraticReference r, ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (quadraticReference_pos r hr).ne' (quadraticReference_ne_top r)⟩⟩

private theorem ae_quadraticReferenceNormalized (r : ℝ) (hr : 0 < r) :
    ∀ᵐ y ∂(quadraticReferenceNormalized r hr).toMeasure, y ∈ Ioo (0:ℝ) r := by
  have h1 : (quadraticReferenceNormalized r hr).toMeasure ≪ quadraticReference r :=
    Measure.smul_absolutelyContinuous
  have h2 : quadraticReference r ≪ volume.restrict (Ioo (0:ℝ) r) :=
    withDensity_absolutelyContinuous _ _
  exact (h1.trans h2).ae_le (ae_restrict_mem measurableSet_Ioo)

private theorem radialTerminalBallMass_eq_integral (T : ℝ≥0) (hT : 0 < T) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    shiftedRadialTerminalBallMass T r v = ∫⁻ y in Ioo (0:ℝ) r,
      ENNReal.ofReal (y^2) * ENNReal.ofReal (radialEndpointCoefficient T ‖v‖ y) := by
  have h : Measurable (fun B => shiftedRadialWiener v B T) :=
    (ContinuousMap.measurable_eval T).comp (measurable_shiftedRadialWiener v)
  have hDen := original_shiftedRadial_endpoint_quadraticDensity T hT v hv
  change P.map (fun B => shiftedRadialWiener v B T) = _ at hDen
  change P ((fun B => shiftedRadialWiener v B T) ⁻¹' Iio r) = _
  rw [← Measure.map_apply h measurableSet_Iio, hDen,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio r ∩ Ioi (0:ℝ) = Ioo (0:ℝ) r by ext y; exact and_comm]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (sq_nonneg y)]

private theorem quadraticReferenceNormalized_lintegral (r : ℝ) (hr : 0 < r)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂(quadraticReferenceNormalized r hr).toMeasure) =
      (radialTerminalBallReferenceMass r)⁻¹ *
        ∫⁻ y in Ioo (0:ℝ) r, ENNReal.ofReal (y^2) * f y := by
  change (∫⁻ y, f y ∂((radialTerminalBallReferenceMass r)⁻¹ • quadraticReference r)) = _
  rw [lintegral_smul_measure,quadraticReference,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    smul_eq_mul]
  rfl

private theorem shiftedRadialTerminalBallMass_normalized_eq_lintegral (T : ℝ≥0) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) :
    (radialTerminalBallReferenceMass r)⁻¹ * shiftedRadialTerminalBallMass T r v =
      ∫⁻ y, ENNReal.ofReal (radialEndpointCoefficient T ‖v‖ y)
        ∂(quadraticReferenceNormalized r hr).toMeasure := by
  have hMeas : Measurable (fun y => ENNReal.ofReal (radialEndpointCoefficient T ‖v‖ y)) := by
    unfold radialEndpointCoefficient
    exact (((measurable_gaussianPDFReal _ _).sub (measurable_gaussianPDFReal _ _)).div
      (measurable_const.mul measurable_id)).ennreal_ofReal
  rw [quadraticReferenceNormalized_lintegral r hr _ hMeas,radialTerminalBallMass_eq_integral T hT r v hv]

/-- The radial transition normalized by the shared quadratic reference
mass converges to the exact terminal Gaussian heat coefficient. -/
theorem tendsto_shiftedRadialTerminalBallMass_normalized (T : ℝ≥0) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hLimit : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (radialTerminalBallReferenceMass (r n))⁻¹ *
      shiftedRadialTerminalBallMass T (r n) v) atTop
      (𝓝 (ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal ‖v‖ T 0))) := by
  let f (y : ℝ) := ENNReal.ofReal (radialEndpointCoefficient T ‖v‖ y)
  have hF : Tendsto f (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal ‖v‖ T 0))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_radialEndpointCoefficient_right T _ (norm_pos_iff.mpr hv))
  have hEq (n : ℕ) := shiftedRadialTerminalBallMass_normalized_eq_lintegral T hT v hv (r n) (hr n)
  simp_rw [hEq]
  exact tendsto_lintegral_shrinking_intervals r hLimit
    (fun n => quadraticReferenceNormalized (r n) (hr n))
    (fun n => ae_quadraticReferenceNormalized (r n) (hr n)) f _ hF


/-- The normalized transition has a dominating constant independent of
the positive start and of the radius used for pinning. -/
theorem shiftedRadialTerminalBallMass_normalized_le (T : ℝ≥0) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) :
    (radialTerminalBallReferenceMass r)⁻¹ * shiftedRadialTerminalBallMass T r v ≤
      ENNReal.ofReal ((2/(T:ℝ))*(Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹) := by
  rw [shiftedRadialTerminalBallMass_normalized_eq_lintegral T hT v hv r hr]
  let c := ENNReal.ofReal ((2/(T:ℝ))*(Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹)
  have hDom : ∀ᵐ y ∂(quadraticReferenceNormalized r hr).toMeasure,
      ENNReal.ofReal (radialEndpointCoefficient T ‖v‖ y) ≤ c := by
    filter_upwards [ae_quadraticReferenceNormalized r hr] with y hy
    exact ENNReal.ofReal_le_ofReal
      (radialEndpointCoefficient_bounds T hT _ y (norm_pos_iff.mpr hv) hy.1).2
  calc
    _ ≤ ∫⁻ _y, c ∂(quadraticReferenceNormalized r hr).toMeasure := lintegral_mono_ae hDom
    _ = c := by simp

private theorem radialEntranceBallMass_eq_integral (T : ℝ≥0) (hT : 0 < T) (r : ℝ) :
    P {B | radialWiener B T < r} = ∫⁻ y in Ioo (0:ℝ) r,
      ENNReal.ofReal (y^2) * ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal 0 T y) := by
  have h : Measurable (fun B => radialWiener B T) :=
    (ContinuousMap.measurable_eval T).comp measurable_radialWiener
  change P ((fun B => radialWiener B T) ⁻¹' Iio r) = _
  rw [← Measure.map_apply h measurableSet_Iio,original_radialWiener_entrance T hT,
    withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio r ∩ Ioi (0:ℝ) = Ioo (0:ℝ) r by ext y; exact and_comm]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (2*y^2/(T:ℝ))*ENNReal.ofReal (gaussianPDFReal 0 T y) = _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*y^2/(T:ℝ)),
    ← ENNReal.ofReal_mul (sq_nonneg y)]
  congr 1
  ring

/-- At the entrance height zero the same normalization tends to the
exact central heat coefficient. -/
theorem tendsto_radialEntranceBallMass_normalized (T : ℝ≥0) (hT : 0 < T)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hLimit : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (radialTerminalBallReferenceMass (r n))⁻¹ *
      P {B | radialWiener B T < r n}) atTop
      (𝓝 (ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal 0 T 0))) := by
  let f (y : ℝ) := ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal 0 T y)
  have hCont : Continuous f :=
    ENNReal.continuous_ofReal.comp (by unfold gaussianPDFReal; fun_prop)
  have hF : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl (n : ℕ) : (radialTerminalBallReferenceMass (r n))⁻¹ * P {B | radialWiener B T < r n} =
      ∫⁻ y, f y ∂(quadraticReferenceNormalized (r n) (hr n)).toMeasure := by
    rw [quadraticReferenceNormalized_lintegral (r n) (hr n) f hCont.measurable,
      radialEntranceBallMass_eq_integral T hT (r n)]
  simp_rw [hl]
  exact tendsto_lintegral_shrinking_intervals r hLimit
    (fun n => quadraticReferenceNormalized (r n) (hr n))
    (fun n => ae_quadraticReferenceNormalized (r n) (hr n)) f _ hF

end WP.Probability.Wiener
