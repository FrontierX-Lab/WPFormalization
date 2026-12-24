import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyNormalApproach
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedArcBoundaryCauchy

/-! Strong L² convergence of the literal nonsingular normal-approach integrals. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

variable {a b : ℝ}

private abbrev segmentMeasure : Measure ℝ := volume.restrict (Icc a b)

lemma curvedCauchyNormalRemainder_zero (γ δ : ℝ → ℂ) (x s : ℝ) :
    curvedCauchyNormalRemainder γ δ x 0 s = curvedCauchyRemainder γ δ (x, s) := by
  simp [curvedCauchyNormalRemainder, curvedCauchyRemainder, ofReal_sub]

private lemma norm_normalRemainder_le (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    {x s : ℝ} (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (ε : ℝ) :
    ‖curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s‖ ≤
      4 * arc.derivativeConstant / arc.chordConstant := by
  by_cases hε : ε = 0
  · rw [hε, curvedCauchyNormalRemainder_zero]
    have h := norm_curved_cauchy_sub_straight_le arc.parameter arc.derivative
      x s arc.chordConstant arc.derivativeConstant arc.chord_pos arc.derivative_nonneg
      (fun t ht => arc.hasDerivAt t (uIcc_subset_Icc hx hs ht))
      (fun t ht => arc.derivative_lipschitz t (uIcc_subset_Icc hx hs ht) s hs)
      (arc.chord_lower x hx s hs)
    exact h.trans (div_le_div_of_nonneg_right (by linarith [arc.derivative_nonneg])
      arc.chord_pos.le)
  · exact norm_curved_cauchy_normal_sub_straight_le arc.parameter arc.derivative
      x s ε arc.chordConstant arc.derivativeConstant hε arc.chord_pos arc.derivative_nonneg
      (hSlope x hx) (hShort x hx s hs)
      (fun t ht => arc.hasDerivAt t (uIcc_subset_Icc hx hs ht))
      (fun t ht => arc.derivative_lipschitz t (uIcc_subset_Icc hx hs ht) x hx)

private def normalRemainderIntegral (arc : RegularCauchyArc a b) (f : RestrictedLineL2 (Icc a b))
    (ε x : ℝ) : ℂ :=
  ∫ s, curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s
    ∂(segmentMeasure (a := a) (b := b))

private def normalRemainderBound (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) : ℝ :=
  ∫ s, (4 * arc.derivativeConstant / arc.chordConstant) * ‖f s‖ ∂(segmentMeasure (a := a) (b := b))

private lemma norm_normalRemainderIntegral_le (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : RestrictedLineL2 (Icc a b)) (ε : ℝ) :
    ∀ᵐ x ∂segmentMeasure (a := a) (b := b),
      ‖normalRemainderIntegral arc f ε x‖ ≤ normalRemainderBound arc f := by
  have hi : Integrable f (segmentMeasure (a := a) (b := b)) :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_normalRemainder_le arc hSlope hShort hx hs ε)
    (norm_nonneg _)

private lemma normalRemainderIntegral_memLp (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : RestrictedLineL2 (Icc a b)) (ε : ℝ) :
    MemLp (normalRemainderIntegral arc f ε) 2 (segmentMeasure (a := a) (b := b)) := by
  have hM : Measurable (fun p : ℝ × ℝ =>
      curvedCauchyNormalRemainder arc.parameter arc.derivative p.1 ε p.2 * f p.2) := by
    have hγ := arc.measurable_parameter
    have hδ := arc.measurable_derivative
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold curvedCauchyNormalRemainder
    fun_prop
  have hStrong : StronglyMeasurable (normalRemainderIntegral arc f ε) :=
    hM.stronglyMeasurable.integral_prod_right'
  exact MemLp.of_bound hStrong.aestronglyMeasurable (normalRemainderBound arc f)
    (norm_normalRemainderIntegral_le arc hSlope hShort f ε)

/-- The exact nonsingular displaced contour integral as an L² function. -/
def normalRemainderL2 (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : RestrictedLineL2 (Icc a b)) (ε : ℝ) : RestrictedLineL2 (Icc a b) :=
  (normalRemainderIntegral_memLp arc hSlope hShort f ε).toLp (normalRemainderIntegral arc f ε)

/-- The original curved remainder converges strongly in L² from both sides
of the actual normal approach. -/
theorem tendsto_normalRemainderL2 (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : RestrictedLineL2 (Icc a b)) :
    Tendsto (normalRemainderL2 arc hSlope hShort f) (𝓝[≠] (0 : ℝ))
      (𝓝 (normalRemainderL2 arc hSlope hShort f 0)) := by
  let μ : Measure ℝ := segmentMeasure (a := a) (b := b)
  let D := normalRemainderIntegral arc f
  let hD := normalRemainderIntegral_memLp arc hSlope hShort f
  let C := normalRemainderBound arc f
  change Tendsto (fun ε => (hD ε).toLp (D ε)) (𝓝[≠] (0 : ℝ)) (𝓝 ((hD 0).toLp (D 0)))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD (D 0) (hD 0)).mpr
  have hDiff (ε : ℝ) : ∀ᵐ x ∂μ, ‖D ε x - D 0 x‖ ≤ 2 * C := by
    filter_upwards [norm_normalRemainderIntegral_le arc hSlope hShort f ε,
      norm_normalRemainderIntegral_le arc hSlope hShort f 0] with x hx hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hPoint : ∀ᵐ x ∂μ, Tendsto (fun ε => D ε x) (𝓝[≠] (0 : ℝ)) (𝓝 (D 0 x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have hh := tendsto_curved_cauchy_normal_remainder_integral arc.parameter arc.derivative hx
      arc.chord_pos arc.derivative_nonneg arc.measurable_parameter arc.measurable_derivative
      (hSlope x hx) (hShort x hx) arc.hasDerivAt
      (fun t ht => arc.derivative_lipschitz t ht x hx) (arc.chord_lower x hx)
      (Lp.stronglyMeasurable f).measurable hi
    simpa only [D, normalRemainderIntegral, curvedCauchyNormalRemainder_zero] using hh
  have hInt : Tendsto (fun ε : ℝ => ∫⁻ x, ‖D ε x - D 0 x‖ₑ ^ (2 : ℝ) ∂μ)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hFin : (∫⁻ _ : ℝ, ENNReal.ofReal (2 * C) ^ (2 : ℝ) ∂μ) ≠ ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top).ne (measure_lt_top μ univ).ne
    have hh := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ)
      (f := fun _ : ℝ => 0) (fun _ : ℝ => ENNReal.ofReal (2 * C) ^ (2 : ℝ))
      (Eventually.of_forall fun ε =>
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          ((hD ε).sub (hD 0)).aestronglyMeasurable.enorm)
      (Eventually.of_forall fun ε => (hDiff ε).mono fun x hx =>
        ENNReal.rpow_le_rpow ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hx))
          (by norm_num))
      hFin (hPoint.mono fun x hx => by
        have h := continuous_enorm.continuousAt.tendsto.comp (hx.sub_const (D 0 x))
        simpa [Function.comp_def] using h.ennrpow_const (2 : ℝ))
    simpa only [lintegral_zero, Function.comp_def, Pi.sub_apply] using hh
  have hNorm (ε : ℝ) :
      eLpNorm (D ε - D 0) 2 μ = (∫⁻ x, ‖D ε x - D 0 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hD ε).sub (hD 0)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply, D, μ]
  change Tendsto (fun ε => eLpNorm (D ε - D 0) 2 μ) (𝓝[≠] (0 : ℝ)) (𝓝 0)
  have hEq :
      (fun ε => eLpNorm (D ε - D 0) 2 μ) =
        fun ε => (∫⁻ x, ‖D ε x - D 0 x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    funext hNorm
  rw [hEq]
  simpa using hInt.ennrpow_const (1 / 2 : ℝ)

/-- The L² displaced remainder is represented by the actual Cauchy kernel difference. -/
theorem normalRemainderL2_ae (arc : RegularCauchyArc a b)
    (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
    (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)
    (f : RestrictedLineL2 (Icc a b)) (ε : ℝ) :
    (normalRemainderL2 arc hSlope hShort f ε : ℝ → ℂ) =ᵐ[segmentMeasure (a := a) (b := b)]
      fun x : ℝ => ∫ s : ℝ in Icc a b,
        curvedCauchyNormalRemainder arc.parameter arc.derivative x ε s * f s :=
  (normalRemainderIntegral_memLp arc hSlope hShort f ε).coeFn_toLp

end WP.Analysis.PainleveCauchyActual
